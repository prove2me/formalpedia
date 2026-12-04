-- Prove2me | solution 1 for BondVoting.Sybil.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:03:35.832991+00:00
-- url     : https://prove2.me/submissions/0e7416f8-af63-417e-b716-92b19fd0f3b2

import Mathlib
import Definitions.hex_ca.hex_52.Def_BondVoting_Sybil_Model

open BondVoting.Sybil

lemma bondPayoff_eq (r θ u ri q t : ℝ) (ht : 0 < t) :
    bondPayoff r θ u ri q t = |u| * θ * q * Real.exp (r * t) - q * (Real.exp (ri * t) - 1) := by
  have hV : bondVote r q t = q * Real.exp (r * t) := by
    simp only [bondVote, bondPrice, if_pos ht, Real.exp_neg, div_inv_eq_mul]
  have hP : Real.exp (r * t) * bondPrice r t = 1 := by
    rw [bondPrice, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [bondPayoff, if_pos ht, hV]
  linear_combination (-(q * (Real.exp (ri * t) - 1))) * hP

theorem solution (r θ u ri T q : ℝ) (hr : 0 < r) (hT : 0 < T)
    (hadm : Admissible r θ u ri) (hq : 0 < q) (hint : ri < θ * |u| * r) :
    (ri ≤ θ * |u| / Real.exp (T * (ri - r)) * r → tStar r θ u ri T = T) ∧
    (θ * |u| / Real.exp (T * (ri - r)) * r < ri →
      tStar r θ u ri T = Real.log (θ * |u| * r / ri) / (ri - r) ∧ tStar r θ u ri T < T) ∧
    tStar r θ u ri T ∈ Set.Ioc 0 T ∧
    ∀ t ∈ Set.Icc 0 T, t ≠ tStar r θ u ri T →
      bondPayoff r θ u ri q t < bondPayoff r θ u ri q (tStar r θ u ri T) := by
  obtain ⟨hA, hrri⟩ := hadm
  have hθu : θ * |u| = |u| * θ := mul_comm _ _
  have hri : 0 < ri := hr.trans hrri
  have hd : 0 < ri - r := sub_pos.2 hrri
  set t0 := Real.log (θ * |u| * r / ri) / (ri - r) with ht0
  have hk : 1 < θ * |u| * r / ri := by rw [one_lt_div hri]; exact hint
  have ht0pos : 0 < t0 := div_pos (Real.log_pos hk) hd
  have hexp0 : Real.exp ((ri - r) * t0) = θ * |u| * r / ri := by
    rw [ht0, mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  have hcond : ri ≤ θ * |u| / Real.exp (T * (ri - r)) * r ↔ T ≤ t0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), ← le_div_iff₀' hri, ht0,
      le_div_iff₀ hd, Real.le_log_iff_exp_le (by linarith)]
  set g : ℝ → ℝ := fun t => |u| * θ * q * Real.exp (r * t) - q * (Real.exp (ri * t) - 1) with hg
  have hgd : ∀ x, HasDerivAt g
      (q * Real.exp (r * x) * (θ * |u| * r - ri * Real.exp ((ri - r) * x))) x := by
    intro x
    have h1 := (((hasDerivAt_id x).const_mul r).exp).const_mul (|u| * θ * q)
    have h2 := ((((hasDerivAt_id x).const_mul ri).exp).sub_const 1).const_mul q
    have : Real.exp (ri * x) = Real.exp ((ri - r) * x) * Real.exp (r * x) := by
      rw [← Real.exp_add]; ring_nf
    refine (h1.sub h2).congr_deriv ?_
    simp only [id, this]; ring
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hmono : StrictMonoOn g (Set.Icc 0 t0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t0) hgc.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hgd x).deriv]
    have h1 : Real.exp ((ri - r) * x) < θ * |u| * r / ri :=
      hexp0 ▸ Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hx.2 hd)
    rw [lt_div_iff₀' hri] at h1
    exact mul_pos (mul_pos hq (Real.exp_pos _)) (by linarith)
  have hanti : StrictAntiOn g (Set.Ici t0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t0) hgc.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hgd x).deriv]
    have h1 : θ * |u| * r / ri < Real.exp ((ri - r) * x) :=
      hexp0 ▸ Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hx hd)
    rw [div_lt_iff₀' hri] at h1
    exact mul_neg_of_pos_of_neg (mul_pos hq (Real.exp_pos _)) (by linarith)
  have hP : ∀ t, 0 < t → bondPayoff r θ u ri q t = g t := fun t ht => bondPayoff_eq r θ u ri q t ht
  have h1 : ri ≤ θ * |u| / Real.exp (T * (ri - r)) * r → tStar r θ u ri T = T := fun h => by
    rw [tStar, if_pos h]
  have h2 : θ * |u| / Real.exp (T * (ri - r)) * r < ri →
      tStar r θ u ri T = t0 ∧ tStar r θ u ri T < T := fun h => by
    have hs : tStar r θ u ri T = t0 := by rw [tStar, if_neg (not_le.2 h), if_pos hint]
    refine ⟨hs, ?_⟩
    rw [hs]
    exact lt_of_not_ge fun h' => (not_le.2 h) (hcond.2 h')
  -- facts about s = tStar
  have hfacts : 0 < tStar r θ u ri T ∧ tStar r θ u ri T ≤ t0 ∧ tStar r θ u ri T ≤ T ∧
      (tStar r θ u ri T < T → tStar r θ u ri T = t0) := by
    by_cases h : ri ≤ θ * |u| / Real.exp (T * (ri - r)) * r
    · rw [h1 h]; exact ⟨hT, hcond.1 h, le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
    · obtain ⟨hs, hsT⟩ := h2 (not_le.1 h)
      rw [hs] at hsT ⊢
      exact ⟨ht0pos, le_rfl, hsT.le, fun _ => rfl⟩
  obtain ⟨hs0, hst0, hsT, hseq⟩ := hfacts
  refine ⟨h1, h2, ⟨hs0, hsT⟩, ?_⟩
  intro t ht hne
  rw [hP _ hs0]
  rcases ht.1.eq_or_lt with h0 | htpos
  · subst h0
    rw [bondPayoff, if_neg (lt_irrefl _)]
    have hg0 : g 0 = |u| * θ * q := by simp [hg]
    have := hmono ⟨le_rfl, ht0pos.le⟩ ⟨hs0.le, hst0⟩ hs0
    rw [hg0] at this
    have : 0 < |u| * θ * q := mul_pos (by linarith) hq
    linarith
  · rw [hP _ htpos]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨htpos.le, hlt.le.trans hst0⟩ ⟨hs0.le, hst0⟩ hlt
    · have hs : tStar r θ u ri T = t0 := hseq (hgt.trans_le ht.2)
      rw [hs] at hgt ⊢
      exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hgt.le) hgt
