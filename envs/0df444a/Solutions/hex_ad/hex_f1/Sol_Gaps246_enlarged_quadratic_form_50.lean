-- Prove2me | solution 1 for Gaps246.enlarged_quadratic_form_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:03:57.080859+00:00
-- url     : https://prove2.me/submissions/f004515c-4049-472f-b1fc-936d6418b0da

import Theorems.hex_6b.hex_74.Thm_Gaps246_unit_cross_error_50
import Theorems.hex_ec.hex_06.Thm_Gaps246_unit_diagonal_upper_50
import Theorems.hex_67.hex_b9.Thm_Gaps246_selberg_diagonal_identity
import Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open scoped PrimeGaps

/-
Copyright (c) 2026 Axiom Math. Released under Apache 2.0.
Simplex scaling lemmas adapted from PrimeGapsLib.
-/
open scoped Pointwise
open EuclideanSpace
theorem smul_stdSimplex (n : ℕ) {c : ℝ} (hc : 0 < c) : c • 𝓡 n = 𝓡(n, c) := by
  ext y
  simp only [Set.mem_smul_set, EuclideanSpace.scaledStdSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hc.le (hx0 i)
    · have hsum : ∑ i, (c • x) i = c * ∑ i, x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
      rw [hsum]
      calc c * ∑ i, x i ≤ c * 1 := mul_le_mul_of_nonneg_left hx1 hc.le
        _ = c := mul_one _
  · rintro ⟨hy0, hy1⟩
    refine ⟨c⁻¹ • y, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr hc).le (hy0 i)
    · have hsum : ∑ i, (c⁻¹ • y) i = c⁻¹ * ∑ i, y i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
      rw [hsum]
      have hbound := mul_le_mul_of_nonneg_left hy1 (inv_pos.mpr hc).le
      rwa [inv_mul_cancel₀ (ne_of_gt hc)] at hbound
    · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
theorem setIntegral_scaledStdSimplex {n : ℕ} {c : ℝ} (hc : 0 < c)
    (G : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in 𝓡(n, c), G x = c ^ n * ∫ x in 𝓡 n, G (c • x) := by
  have hne : (c ^ n) ≠ 0 := by positivity
  have key := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (volume : Measure (EuclideanSpace ℝ (Fin n))) G (𝓡 n) hc
  rw [finrank_euclideanSpace_fin, smul_stdSimplex n hc] at key
  rw [key, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
theorem solution
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2)) :
    ∃ A T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.massMain 50 N δ θ ε F ≤
        PG246Weights.scale 50 N δ θ * (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) +
        A * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) := by
  let c := 1 + ε
  have hc : 0 < c := by unfold c; linarith
  let b := (θ / 2 - δ) * c
  have hb : b ∈ Set.Ioo (0:ℝ) (1/2) := by
    refine ⟨mul_pos (sub_pos.mpr hd.2) hc, ?_⟩
    have hx : c * θ < 1 := (lt_div_iff₀ ht.1).mp hr
    unfold b
    nlinarith [mul_pos hd.1 hc]
  let G := fun x : EuclideanSpace ℝ (Fin 50) => F (c • x)
  have hg : ContDiff ℝ (⊤ : ℕ∞) G := hf.comp (contDiff_const_smul _)
  have hgs : Function.support G ⊆ 𝓡 50 := by
    intro x hx
    have hmem : c • x ∈ enlargedSimplex 50 ε := hs hx
    refine ⟨fun i => ?_, ?_⟩
    · have h := hmem.1 i
      rw [PiLp.smul_apply, smul_eq_mul] at h
      exact (mul_nonneg_iff_of_pos_left hc).mp h
    · apply (mul_le_mul_iff_right₀ hc).mp
      rw [mul_one, mul_sum]
      simpa only [PiLp.smul_apply, smul_eq_mul] using hmem.2
  obtain ⟨A,T₁,h₁⟩ := Gaps246.unit_cross_error_50 b hb G hg hgs
  obtain ⟨B,T₂,h₂⟩ := Gaps246.unit_diagonal_upper_50 b hb G hg hgs
  refine ⟨(A+B)*c^50, max 1 (max T₁ T₂), ?_⟩
  intro N hN
  obtain ⟨hn,ht'⟩ := max_le_iff.mp hN
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp ht'
  have hn0 := lt_of_lt_of_le zero_lt_one hn
  have hradius : PG246Weights.radius N 0 (2*b) = PG246Weights.radius N δ θ ^ c := by
    unfold PG246Weights.radius b
    rw [← Real.rpow_mul hn0.le, sub_zero, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hlog : Real.log (PG246Weights.radius N 0 (2*b)) =
      c * Real.log (PG246Weights.radius N δ θ) := by
    rw [hradius]
    exact Real.log_rpow (show 0 < PG246Weights.radius N δ θ from Real.rpow_pos_of_pos hn0 _) c
  have hdom : PG246Weights.domain 50 N 0 (2*b) 0 = PG246Weights.domain 50 N δ θ ε := by
    unfold PG246Weights.domain
    rw [add_zero, Real.rpow_one, hradius]
  have hlam : PG246Weights.lambdaEps 50 N 0 (2*b) 0 G = PG246Weights.lambdaEps 50 N δ θ ε F := by
    funext d
    unfold PG246Weights.lambdaEps
    rw [add_zero, Real.rpow_one, hlog, hradius]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    unfold G
    rw [← WithLp.toLp_smul]
    congr 3
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, mul_div_mul_left _ _ hc.ne']
  have hm : PG246Weights.massMain 50 N 0 (2*b) 0 G = PG246Weights.massMain 50 N δ θ ε F := by
    unfold PG246Weights.massMain
    rw [hdom, hlam]
  have sc : PG246Weights.scale 50 N 0 (2*b) = c^50 * PG246Weights.scale 50 N δ θ := by
    unfold PG246Weights.scale
    rw [hlog, mul_pow]
    ring
  have intEq : (∫ x in enlargedSimplex 50 ε, (F x)^2) = c^50 * ∫ x in 𝓡 50, (G x)^2 :=
    setIntegral_scaledStdSimplex hc (fun x => (F x)^2)
  have ha := h₁ N hn₁
  rw [hm, Gaps246.selberg_diagonal_identity] at ha
  refine (sub_le_iff_le_add.mp ha).trans ((add_le_add le_rfl (h₂ N hn₂)).trans_eq ?_)
  rw [sc, intEq]
  ring
