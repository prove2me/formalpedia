-- Prove2me | solution 1 for ThermalMPSChain.lemma_8_3
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:16:42.75038+00:00
-- url     : https://prove2.me/submissions/5aa83a24-987b-4f03-93c3-2be4ee82c3a6

import Mathlib

set_option autoImplicit false

open scoped BigOperators Matrix Nat

theorem w14_ThermalMPSChain_lemma_8_3_A (Δ : ℝ) (hΔ : 3 ≤ Δ) :
    1 < (Δ / Real.log 2) ^ (2 : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  apply Real.one_lt_rpow _ (by norm_num)
  rw [lt_div_iff₀ h2]; linarith

theorem w14_ThermalMPSChain_lemma_8_3_B (Δ x : ℝ) (hΔ : 3 ≤ Δ) (hx : 2 ≤ x)
    (h : Δ ≤ Real.log x) : (Δ / Real.log x) ^ x ≤ 1 := by
  have hL : 0 < Real.log x := by linarith
  apply Real.rpow_le_one (by positivity) _ (by linarith)
  rw [div_le_one hL]; exact h

theorem w14_ThermalMPSChain_lemma_8_3_C (Δ x : ℝ) (hΔ : 3 ≤ Δ) (hx : 2 ≤ x)
    (h : 1 < (Δ / Real.log x) ^ x) :
    x ≤ Real.exp Δ ∧ (Δ / Real.log x) ^ x ≤ Real.exp (Real.exp Δ) := by
  have hx0 : 0 < x := by linarith
  have hlt : Real.log x < Δ := by
    by_contra hc
    have := w14_ThermalMPSChain_lemma_8_3_B Δ x hΔ hx (not_lt.1 hc)
    linarith
  have hL2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL : (1 / 2 : ℝ) < Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  refine ⟨((Real.log_lt_iff_lt_exp hx0).1 hlt).le, ?_⟩
  have hb : 0 < Δ / Real.log x := by positivity
  rw [Real.rpow_def_of_pos hb, Real.exp_le_exp]
  set L := Real.log x with hLdef
  set v := Δ - L with hv
  have hv0 : 0 < v := by rw [hv]; linarith
  have h1 : Real.log (Δ / L) ≤ Δ / L - 1 := Real.log_le_sub_one_of_pos hb
  have h2 : Δ / L - 1 = v / L := by rw [hv]; field_simp
  have h3 : v / L ≤ 2 * v := by
    rw [div_le_iff₀ hL0]; nlinarith
  have h4 : 2 * v ≤ Real.exp v := by
    have := Real.quadratic_le_exp_of_nonneg hv0.le
    nlinarith [sq_nonneg (v - 1)]
  have h5 : x = Real.exp L := (Real.exp_log hx0).symm
  have h6 : Real.exp Δ = Real.exp v * Real.exp L := by
    rw [← Real.exp_add]; congr 1; rw [hv]; ring
  rw [h6]
  have : Real.log (Δ / L) ≤ Real.exp v := by linarith
  calc Real.log (Δ / L) * x ≤ Real.exp v * x := mul_le_mul_of_nonneg_right this hx0.le
    _ = Real.exp v * Real.exp L := by rw [← h5]

theorem solution (Δ : ℝ) (hΔ : 3 ≤ Δ) :
    ((∃ t₀ : ℕ, 2 ≤ t₀ ∧
        ∀ t : ℕ, 2 ≤ t → (Δ / Real.log t) ^ t ≤ (Δ / Real.log t₀) ^ t₀) ∧
    ∀ t₀ : ℕ, 2 ≤ t₀ → (∀ t : ℕ, 2 ≤ t → (Δ / Real.log t) ^ t ≤ (Δ / Real.log t₀) ^ t₀) →
      (t₀ : ℝ) ≤ Real.exp Δ ∧ (Δ / Real.log t₀) ^ t₀ ≤ Real.exp (Real.exp Δ)) ∧
    (∃ x₀ : ℝ, 2 ≤ x₀ ∧
        ∀ x : ℝ, 2 ≤ x → (Δ / Real.log x) ^ x ≤ (Δ / Real.log x₀) ^ x₀) ∧
    ∀ x₀ : ℝ, 2 ≤ x₀ → (∀ x : ℝ, 2 ≤ x → (Δ / Real.log x) ^ x ≤ (Δ / Real.log x₀) ^ x₀) →
      x₀ ≤ Real.exp Δ ∧ (Δ / Real.log x₀) ^ x₀ ≤ Real.exp (Real.exp Δ) := by
  have hA := w14_ThermalMPSChain_lemma_8_3_A Δ hΔ
  have hexp : (2 : ℝ) ≤ Real.exp Δ := by
    have := Real.add_one_le_exp Δ; linarith
  simp only [← Real.rpow_natCast]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · set K := ⌈Real.exp Δ⌉₊ with hK
    have hK2 : 2 ≤ K := by
      have : (2 : ℝ) ≤ K := hexp.trans (Nat.le_ceil _)
      exact_mod_cast this
    obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image (Finset.Icc 2 K)
      (fun t : ℕ => (Δ / Real.log t) ^ (t : ℝ)) ⟨2, Finset.mem_Icc.2 ⟨le_rfl, hK2⟩⟩
    rw [Finset.mem_Icc] at ht₀
    refine ⟨t₀, ht₀.1, fun t ht => ?_⟩
    by_cases htK : t ≤ K
    · exact hmax t (Finset.mem_Icc.2 ⟨ht, htK⟩)
    · have h2 := hmax 2 (Finset.mem_Icc.2 ⟨le_rfl, hK2⟩)
      simp only [Nat.cast_ofNat] at h2
      have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
      have hKt : Real.exp Δ ≤ t := by
        have : (K : ℝ) ≤ t := by exact_mod_cast (not_le.1 htK).le
        exact (Nat.le_ceil _).trans this
      have hlog : Δ ≤ Real.log t := by
        rw [Real.le_log_iff_exp_le (by linarith)]; exact hKt
      have := w14_ThermalMPSChain_lemma_8_3_B Δ t hΔ htR hlog
      linarith
  · intro t₀ ht₀ hmax
    have h2 := hmax 2 le_rfl
    simp only [Nat.cast_ofNat] at h2
    exact w14_ThermalMPSChain_lemma_8_3_C Δ t₀ hΔ (by exact_mod_cast ht₀) (by linarith)
  · have hcont : ContinuousOn (fun x : ℝ => (Δ / Real.log x) ^ x) (Set.Icc 2 (Real.exp Δ)) := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hL : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
      have hb : 0 < Δ / Real.log x := by positivity
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.rpow
      · exact continuousAt_const.div (Real.continuousAt_log hx0.ne') hL.ne'
      · exact continuousAt_id
      · exact Or.inl hb.ne'
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨2, Set.left_mem_Icc.2 hexp⟩ hcont
    refine ⟨x₀, hx₀.1, fun x hx => ?_⟩
    by_cases hxK : x ≤ Real.exp Δ
    · exact hmax ⟨hx, hxK⟩
    · have h2 : (Δ / Real.log 2) ^ (2 : ℝ) ≤ (Δ / Real.log x₀) ^ x₀ :=
        hmax (Set.left_mem_Icc.2 hexp)
      have hlog : Δ ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le (by linarith)]; exact (not_le.1 hxK).le
      have := w14_ThermalMPSChain_lemma_8_3_B Δ x hΔ hx hlog
      linarith
  · intro x₀ hx₀ hmax
    have h2 := hmax 2 le_rfl
    exact w14_ThermalMPSChain_lemma_8_3_C Δ x₀ hΔ hx₀ (by linarith)
