-- Prove2me | solution 1 for Loeffen2008.Bridges.safeGridCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:00:49.156055+00:00
-- url     : https://prove2.me/submissions/07f5d9cd-f7b7-4627-9751-8953b57713b3

import Theorems.hex_f9.hex_21.Thm_AvramDividend_Classical_dividendMeasure_Ioc_rightLimit
import Theorems.hex_10.hex_57.Thm_Loeffen2008_Bridges_fineGridInnerCash
import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ B : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω)
    (u : ℕ → ℝ≥0) (n : ℕ) (hu : Monotone u) (hu0 : u 0 = 0)
    (h : ℝ) (hmesh : ∀ i < n, (u (i+1) : ℝ) ≤ (u i : ℝ)+h)
    (hsafe : ∀ t ≤ u n, x+δ+X.X t ω ≤ B)
    (α : ℝ≥0∞) (W : ℝ → ℝ≥0∞) (hW : Antitone W) :
    α*(∫⁻ s in {s | 0 < s ∧ s ≤ (u n : ℝ) ∧ ENNReal.ofReal (s+h) < ruinTime X x D ω},
      W (s+h) ∂(dividendMeasure D ω)) ≤
      ∑ i ∈ Finset.range n,
        if (∀ j ≤ i+1, (u j : ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u j) ω ≤ B) then
          W (u (i+1) : ℝ)*(α*ENNReal.ofReal (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω)) else 0 := by
  classical
  let μ := dividendMeasure D ω
  let V := fun i : ℕ => (u i : ℝ)
  have hCast (k : ℕ) : ENNReal.ofReal (V k) = (u k : ℝ≥0∞) := by
    exact ENNReal.ofReal_coe_nnreal
  have hh := Loeffen2008.Bridges.fineGridInnerCash μ V n (by simp [V,hu0]) h hmesh (ruinTime X x D ω) W hW
  have Hoe (i : ℕ) (hi : i ∈ Finset.range n) :
      (∀ j ≤ i+1, (u j : ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u j) ω ≤ B)
        ↔ (u (i+1) : ℝ≥0∞) < ruinTime X x D ω := by
    constructor
    · exact fun H => (H (i+1) le_rfl).1
    · intro H j hj
      refine ⟨(ENNReal.coe_le_coe.mpr (hu hj)).trans_lt H,?_⟩
      exact hsafe _ (hu (hj.trans (by have hi' := Finset.mem_range.mp hi; omega)))
  have hMass (i : ℕ) : μ (Ioc (V i) (V (i+1))) =
      ENNReal.ofReal (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω) :=
    dividendMeasure_Ioc_rightLimit D hD ω (u i) (u (i+1))
  have HE : (∑ i ∈ Finset.range n,
      if (∀ j ≤ i+1, (u j : ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u j) ω ≤ B) then
        W (u (i+1) : ℝ)*(α*ENNReal.ofReal (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω)) else 0) =
      α * ∑ i ∈ Finset.range n, if ENNReal.ofReal (V (i+1)) < ruinTime X x D ω then
        W (V (i+1))*μ (Ioc (V i) (V (i+1))) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have H := Hoe i hi
    rw [hCast]
    by_cases Ht : (u (i+1) : ℝ≥0∞) < ruinTime X x D ω
    · have Hr := H.mpr Ht
      simp only [if_pos Ht,if_pos Hr,hMass,V]
      ac_rfl
    · rw [if_neg Ht,if_neg (Ht ∘ H.mp),mul_zero]
  rw [HE]
  gcongr
