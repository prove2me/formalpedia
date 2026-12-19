-- Prove2me | solution 1 for AirrW2StarMonogamy.socp_star_duality_equiv
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:02:04.256912+00:00
-- url     : https://prove2.me/submissions/cd2f9f2a-9835-475a-a7a2-4cf503d7f932

import Mathlib
import Definitions.hex_1c.hex_dd.Def_AirrW2StarMonogamy

set_option autoImplicit false

open Finset
open AirrW2StarMonogamy

namespace AirrW2StarMonogamy

lemma sm_normSq_succ {k : ℕ} (v : Fin (k + 1) → ℝ) :
    normSq v = v 0 ^ 2 + ∑ j : Fin k, v j.succ ^ 2 := by
  unfold normSq; rw [Fin.sum_univ_succ]

lemma sm_Q_smul {k : ℕ} (w : Fin k → ℝ) (c : ℝ) (v : Fin (k + 1) → ℝ) :
    starHalfLapQuad w (c • v) = c ^ 2 * starHalfLapQuad w v := by
  unfold starHalfLapQuad
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ∑ j : Fin k, w j * (c * v 0 - c * v j.succ) ^ 2
      = c ^ 2 * ∑ j : Fin k, w j * (v 0 - v j.succ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [this]; ring

lemma sm_norm_smul {k : ℕ} (c : ℝ) (v : Fin (k + 1) → ℝ) :
    normSq (c • v) = c ^ 2 * normSq v := by
  unfold normSq
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)

lemma sm_bdd {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (v : Fin (k + 1) → ℝ)
    (hv : normSq v = 1) : starHalfLapQuad w v ≤ ∑ j, w j := by
  unfold starHalfLapQuad
  have h1 : ∀ j : Fin k, w j * (v 0 - v j.succ) ^ 2 ≤ w j * 2 := by
    intro j
    have h2 : v j.succ ^ 2 ≤ ∑ j : Fin k, v j.succ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin k => v j.succ ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h3 := sm_normSq_succ v
    apply mul_le_mul_of_nonneg_left _ (hw j)
    nlinarith [sq_nonneg (v 0 + v j.succ)]
  have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 j)
  rw [← Finset.sum_mul] at this
  linarith

lemma sm_weak {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (v : Fin (k + 1) → ℝ) :
    starHalfLapQuad w v ≤ lambdaStar w * normSq v := by
  by_cases h : normSq v = 0
  · have h3 := sm_normSq_succ v
    have h4 : v 0 ^ 2 = 0 := by
      have : 0 ≤ ∑ j : Fin k, v j.succ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      nlinarith [sq_nonneg (v 0)]
    have h5 : ∀ j : Fin k, v j.succ ^ 2 = 0 := by
      intro j
      have h2 : v j.succ ^ 2 ≤ ∑ j : Fin k, v j.succ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin k => v j.succ ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j)
      nlinarith [sq_nonneg (v j.succ)]
    have h6 : v 0 = 0 := by simpa using h4
    have : starHalfLapQuad w v = 0 := by
      unfold starHalfLapQuad
      rw [Finset.sum_eq_zero]
      · simp
      · intro j _
        have : v j.succ = 0 := by simpa using h5 j
        rw [h6, this]; simp
    rw [this, h]; simp
  · have hn : 0 < normSq v := by
      rcases lt_or_eq_of_le (show 0 ≤ normSq v from Finset.sum_nonneg (fun i _ => sq_nonneg _)) with h' | h'
      · exact h'
      · exact absurd h'.symm h
    set n := normSq v with hndef
    set c : ℝ := 1 / Real.sqrt n with hcdef
    have hc : c ^ 2 * n = 1 := by
      rw [hcdef, div_pow, Real.sq_sqrt hn.le]; field_simp
    have hu : normSq (c • v) = 1 := by rw [sm_norm_smul, ← hndef]; exact hc
    have hbdd : BddAbove { r : ℝ | ∃ v : Fin (k + 1) → ℝ, normSq v = 1 ∧ r = starHalfLapQuad w v } := by
      refine ⟨∑ j, w j, ?_⟩
      rintro r ⟨u, hu1, rfl⟩
      exact sm_bdd w hw u hu1
    have hle : starHalfLapQuad w (c • v) ≤ lambdaStar w :=
      le_csSup hbdd ⟨c • v, hu, rfl⟩
    rw [sm_Q_smul] at hle
    have e : starHalfLapQuad w v = n * (c ^ 2 * starHalfLapQuad w v) := by
      linear_combination (-(starHalfLapQuad w v)) * hc
    rw [e]
    nlinarith

lemma sm_lam_nonneg {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ lambdaStar w := by
  have h := sm_weak w hw (fun _ => (1 : ℝ))
  have h0 : starHalfLapQuad w (fun _ => (1 : ℝ)) = 0 := by
    unfold starHalfLapQuad; simp
  have h1 : normSq (fun _ : Fin (k + 1) => (1 : ℝ)) = (k + 1 : ℝ) := by
    unfold normSq; simp
  rw [h0, h1] at h
  by_contra hneg
  push_neg at hneg
  nlinarith [(by positivity : (0 : ℝ) < k + 1)]

lemma sm_forward {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j)
    (t : ℝ) (ht : 0 ≤ t) (hb : t ^ 2 + ∑ j : Fin k, (max (Real.sqrt (x j) - t) 0) ^ 2 ≤ 1 / 2)
    (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∑ j : Fin k, w j * x j ≤ lambdaStar w := by
  set v : Fin (k + 1) → ℝ := Fin.cons (-t) (fun j => max (Real.sqrt (x j) - t) 0) with hv
  have hv0 : v 0 = -t := by simp [hv]
  have hvs : ∀ j : Fin k, v j.succ = max (Real.sqrt (x j) - t) 0 := by intro j; simp [hv]
  have hn : normSq v ≤ 1 / 2 := by
    rw [sm_normSq_succ, hv0]
    simp only [hvs]; nlinarith
  have hQ : (1 / 2 : ℝ) * ∑ j : Fin k, w j * x j ≤ starHalfLapQuad w v := by
    unfold starHalfLapQuad
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hw j)
    rw [hv0, hvs]
    have hs := Real.sq_sqrt (hx j)
    have hs0 := Real.sqrt_nonneg (x j)
    rcases le_total (Real.sqrt (x j) - t) 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hw' := sm_weak w hw v
  have hl := sm_lam_nonneg hk w hw
  nlinarith

lemma sm_edge (t y a b : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    (if t < y then (y - t) / y else 0) * (a - b) ^ 2
      ≤ max (y - t) 0 / t * a ^ 2 + b ^ 2 := by
  split_ifs with h
  · have hy' : 0 < y := by linarith
    rw [max_eq_left (by linarith)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add' _ _ _ ht.ne', div_le_div_iff₀ hy' ht]
    nlinarith [sq_nonneg ((y - t) * a + t * b), mul_pos hy' ht]
  · rw [zero_mul]
    have : max (y - t) 0 = 0 := max_eq_right (by linarith)
    rw [this]; simp; positivity

lemma sm_backward {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j)
    (H : ∀ w : Fin k → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin k, w j * x j ≤ lambdaStar w) :
    ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 + ∑ j : Fin k, (max (Real.sqrt (x j) - t) 0) ^ 2 ≤ 1 / 2 := by
  by_contra hnot
  push_neg at hnot
  set y : Fin k → ℝ := fun j => Real.sqrt (x j) with hy
  have hy0 : ∀ j, 0 ≤ y j := fun j => Real.sqrt_nonneg _
  have hyx : ∀ j, y j ^ 2 = x j := fun j => Real.sq_sqrt (hx j)
  set M : ℝ := ∑ j, y j with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun j _ => hy0 j)
  set φ : ℝ → ℝ := fun t => t - ∑ j, max (y j - t) 0 with hφ
  have hcont : ContinuousOn φ (Set.Icc 0 M) := by
    apply Continuous.continuousOn
    simp only [hφ]
    fun_prop
  have hφ0 : φ 0 ≤ 0 := by
    simp only [hφ]
    have : ∑ j, max (y j - 0) 0 = M := by
      apply Finset.sum_congr rfl; intro j _; simp [max_eq_left (hy0 j)]
    rw [this]; linarith
  have hφM : 0 ≤ φ M := by
    simp only [hφ]
    have : ∑ j, max (y j - M) 0 = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have : y j ≤ M := Finset.single_le_sum (f := y) (fun i _ => hy0 i) (Finset.mem_univ j)
      simp [max_eq_right (by linarith : y j - M ≤ 0)]
    rw [this]; linarith
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hM0 hcont ⟨hφ0, hφM⟩
  have ht0 : 0 ≤ t := ht.1
  have hts : t = ∑ j, max (y j - t) 0 := by simp only [hφ] at hφt; linarith
  have hh := hnot t ht0
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht0 with h | h
    · exact h
    · exfalso
      have hz : ∀ j ∈ (Finset.univ : Finset (Fin k)), max (y j - t) 0 = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun j => max (y j - t) 0) (fun j _ => le_max_right _ _)).1 (by rw [← hts]; exact h.symm)
        exact this
      have : ∑ j : Fin k, (max (Real.sqrt (x j) - t) 0) ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have := hz j hj
        simp only [hy] at this
        rw [this]; norm_num
      rw [this, ← h] at hh; norm_num at hh
  set w : Fin k → ℝ := fun j => if t < y j then (y j - t) / y j else 0 with hw
  have hw0 : ∀ j, 0 ≤ w j := by
    intro j; simp only [hw]; split_ifs with h
    · exact div_nonneg (by linarith) (hy0 j)
    · exact le_refl _
  have h1 := H w hw0
  have hbdd : lambdaStar w ≤ 1 / 2 := by
    apply csSup_le
    · refine ⟨starHalfLapQuad w (fun _ => (1 / Real.sqrt (k + 1 : ℝ))), fun _ => (1 / Real.sqrt (k + 1 : ℝ)), ?_, rfl⟩
      unfold normSq; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_pow, Real.sq_sqrt (by positivity)]; push_cast; field_simp
    · rintro r ⟨v, hv1, rfl⟩
      unfold starHalfLapQuad
      have e1 : ∀ j : Fin k, w j * (v 0 - v j.succ) ^ 2
          ≤ max (y j - t) 0 / t * v 0 ^ 2 + v j.succ ^ 2 := fun j => sm_edge t (y j) _ _ htpos (hy0 j)
      have e2 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => e1 j)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hts, div_self htpos.ne', one_mul] at e2
      have := sm_normSq_succ v
      linarith
  have hsum : ∑ j : Fin k, w j * x j = t ^ 2 + ∑ j : Fin k, (max (Real.sqrt (x j) - t) 0) ^ 2 := by
    have : ∀ j : Fin k, w j * x j = t * max (y j - t) 0 + (max (Real.sqrt (x j) - t) 0) ^ 2 := by
      intro j
      have hx' := hyx j
      have hy' := hy0 j
      simp only [hw]
      show _ = t * max (y j - t) 0 + (max (y j - t) 0) ^ 2
      split_ifs with h
      · have hpos : 0 < y j := by linarith
        rw [max_eq_left (by linarith), ← hx']; field_simp; ring
      · rw [max_eq_right (by linarith)]; simp
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, ← Finset.mul_sum, ← hts]
    ring
  linarith

end AirrW2StarMonogamy

theorem solution (k : ℕ) (hk : 1 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j) :
    AirrW2StarMonogamy.InStarMonogamyBody x ↔
      ∀ w : Fin k → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin k, w j * x j ≤ AirrW2StarMonogamy.lambdaStar w := by
  constructor
  · rintro ⟨_, t, ht, hb⟩ w hw
    exact AirrW2StarMonogamy.sm_forward hk x hx t ht hb w hw
  · intro H
    exact ⟨hx, AirrW2StarMonogamy.sm_backward hk x hx H⟩
