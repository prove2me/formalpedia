-- Prove2me | solution 1 for FoundationsML.MultiClass.gamma_margin_empirical_to_true_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:51:33.358956+00:00
-- url     : https://prove2.me/submissions/99447dba-a764-4491-a69d-a842a24c2458

import Mathlib

open Real

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (n : ℕ) (hn : 0 < n) (p q : ℝ → ℝ)
    (hp : Monotone p) (hq : Monotone q) (hq0 : ∀ x, 0 ≤ q x) (A A' : ℝ)
    (hA : 2 * (2 : ℝ) ^ (2 / γ) ≤ A) (hAA' : 4 * A' ≤ A ^ γ)
    (hgood : ∀ j : ℕ, q ((2 : ℝ) ^ (-(2 * (j : ℝ) / γ))) ≤ (n : ℝ) ^ (γ / 2 - 1) * 4 ^ j →
      p ((2 : ℝ) ^ (-(2 * (j : ℝ) / γ)) / 2) < A' * ((n : ℝ) ^ (γ / 2 - 1) * 4 ^ j)) :
    A⁻¹ * sSup {d : ℝ | d ∈ Set.Ioo 0 1 ∧ d ^ γ * q d ≤ (n : ℝ) ^ (-1 + γ / 2)} ≤
      sSup {d : ℝ | d ∈ Set.Ioo 0 1 ∧ d ^ γ * p d ≤ (n : ℝ) ^ (-1 + γ / 2)} := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := (n : ℝ) ^ (-1 + γ / 2) with hc
  have hcpos : 0 < c := by positivity
  set δ : ℕ → ℝ := fun j => (2 : ℝ) ^ (-(2 * (j : ℝ) / γ)) with hδ
  set Sq := {d : ℝ | d ∈ Set.Ioo 0 1 ∧ d ^ γ * q d ≤ c} with hSq
  set Sp := {d : ℝ | d ∈ Set.Ioo 0 1 ∧ d ^ γ * p d ≤ c} with hSp
  have hbq : BddAbove Sq := ⟨1, fun d hd => hd.1.2.le⟩
  have hbp : BddAbove Sp := ⟨1, fun d hd => hd.1.2.le⟩
  have hSp0 : 0 ≤ sSup Sp := Real.sSup_nonneg fun d hd => hd.1.1.le
  have hA1 : 2 ≤ A := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / γ) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hApos : 0 < A := by linarith
  set dh := sSup Sq with hdh
  rcases le_or_gt dh 0 with hle | hdpos
  · calc A⁻¹ * dh ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      _ ≤ sSup Sp := hSp0
  have hSqne : Sq.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [hdh, h, Real.sSup_empty] at hdpos
    exact lt_irrefl _ hdpos
  have hdh1 : dh ≤ 1 := csSup_le hSqne fun d hd => hd.1.2.le
  -- dyadic facts
  have hδpos : ∀ j, 0 < δ j := fun j => by positivity
  have hδ0 : δ 0 = 1 := by simp [hδ]
  have hδsucc : ∀ j, δ (j + 1) * (2 : ℝ) ^ (2 / γ) = δ j := by
    intro j; simp only [hδ]; rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; field_simp; ring
  have hδγ : ∀ j : ℕ, δ j ^ γ = ((4 : ℝ) ^ j)⁻¹ := by
    intro j; simp only [hδ]
    rw [← Real.rpow_mul (by norm_num), show -(2 * (j : ℝ) / γ) * γ = -((2 * j : ℕ) : ℝ) by
      push_cast; field_simp, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul]; norm_num
  have hδtend : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have : δ = fun j : ℕ => (((2 : ℝ) ^ (2 / γ))⁻¹) ^ j := by
      funext j; simp only [hδ]
      rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [this]
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    apply inv_lt_one_of_one_lt₀
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  -- find the first j with δ j < dh
  have hex : ∃ j, δ j < dh := by
    have := (hδtend.eventually (gt_mem_nhds hdpos)).exists; exact this
  classical
  have hjlt0 : δ (Nat.find hex) < dh := Nat.find_spec hex
  have hj1 : Nat.find hex ≠ 0 := by
    intro h0; rw [h0, hδ0] at hjlt0; linarith
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero hj1
  have hjlt : δ (i + 1) < dh := by rw [← hi]; exact hjlt0
  have hdi : dh ≤ δ i := by
    have := Nat.find_min hex (show i < Nat.find hex by omega); push Not at this; exact this
  -- empirical step: q(δ_{i+1}) ≤ ε_{i+1}
  have hqj : q (δ (i + 1)) ≤ (n : ℝ) ^ (γ / 2 - 1) * 4 ^ (i + 1) := by
    obtain ⟨d, hd, hdlt⟩ := exists_lt_of_lt_csSup hSqne hjlt
    have h1 : δ (i + 1) ^ γ * q (δ (i + 1)) ≤ d ^ γ * q d := by
      apply mul_le_mul (Real.rpow_le_rpow (hδpos _).le hdlt.le hγ0.le) (hq hdlt.le) (hq0 _)
        (Real.rpow_nonneg hd.1.1.le _)
    have h2 := h1.trans hd.2
    rw [hδγ] at h2
    have h4 : (0 : ℝ) < 4 ^ (i + 1) := by positivity
    rw [inv_mul_le_iff₀ h4] at h2
    calc q (δ (i + 1)) ≤ 4 ^ (i + 1) * c := h2
      _ = (n : ℝ) ^ (γ / 2 - 1) * 4 ^ (i + 1) := by rw [hc]; ring_nf
  have hpj := hgood (i + 1) hqj
  -- conclude
  by_contra hcon
  push Not at hcon
  set x := δ i / A with hx
  have hxpos : 0 < x := div_pos (hδpos i) hApos
  have hδi1 : δ i ≤ 1 := by
    simp only [hδ]; apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have : 0 ≤ 2 * (i : ℝ) / γ := by positivity
    linarith
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hApos]; linarith
  have hxgt : sSup Sp < x := by
    calc sSup Sp < A⁻¹ * dh := hcon
      _ ≤ A⁻¹ * δ i := by gcongr
      _ = x := by rw [hx]; ring
  have hxnot : ¬ (x ^ γ * p x ≤ c) := by
    intro h
    have : x ≤ sSup Sp := le_csSup hbp ⟨⟨hxpos, hx1⟩, h⟩
    linarith
  push Not at hxnot
  have hxle : x ≤ δ (i + 1) / 2 := by
    rw [hx, div_le_div_iff₀ hApos (by norm_num), ← hδsucc i]
    have := hδpos (i + 1)
    nlinarith
  have hpx : p x < A' * ((n : ℝ) ^ (γ / 2 - 1) * 4 ^ (i + 1)) := lt_of_le_of_lt (hp hxle) hpj
  have hxγ : x ^ γ = ((4 : ℝ) ^ i)⁻¹ * (A ^ γ)⁻¹ := by
    rw [hx, Real.div_rpow (hδpos i).le hApos.le, hδγ]; ring
  have hxγpos : 0 < x ^ γ := Real.rpow_pos_of_pos hxpos _
  have key : c < x ^ γ * (A' * ((n : ℝ) ^ (γ / 2 - 1) * 4 ^ (i + 1))) :=
    lt_of_lt_of_le hxnot (by have := mul_lt_mul_of_pos_left hpx hxγpos; linarith)
  rw [hxγ] at key
  have hAγ : 0 < A ^ γ := Real.rpow_pos_of_pos hApos _
  have e : ((4 : ℝ) ^ i)⁻¹ * (A ^ γ)⁻¹ * (A' * ((n : ℝ) ^ (γ / 2 - 1) * 4 ^ (i + 1))) =
      (4 * A' / A ^ γ) * c := by
    rw [hc, show (-1 + γ / 2) = (γ / 2 - 1) by ring, pow_succ]; field_simp
  rw [e] at key
  have : 4 * A' / A ^ γ ≤ 1 := by rw [div_le_one hAγ]; exact hAA'
  nlinarith
