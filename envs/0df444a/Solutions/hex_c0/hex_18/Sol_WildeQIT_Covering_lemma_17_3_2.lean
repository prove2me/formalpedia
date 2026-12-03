-- Prove2me | solution 1 for WildeQIT.Covering.lemma_17_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:30:33.775001+00:00
-- url     : https://prove2.me/submissions/fabc54a0-c55d-4bb7-b61e-144b59c92b31

import Mathlib
import Definitions.hex_4f.hex_9e.Def_WildeQIT_Covering_expectation
open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

lemma wom_cs {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosDef)
    (r v : n → ℂ) :
    ‖r ⬝ᵥ v‖ ^ 2 ≤ (r ⬝ᵥ (A⁻¹ *ᵥ star r)).re * (star v ⬝ᵥ (A *ᵥ v)).re := by
  let _ := A.toSeminormedAddCommGroup hA.posSemidef
  let _ := A.toInnerProductSpace hA.posSemidef
  have hAi : A⁻¹ᴴ = A⁻¹ := hA.inv.isHermitian.eq
  have hu : IsUnit A.det := hA.isUnit.map Matrix.detMonoidHom
  have hs : star (A⁻¹ *ᵥ star r) = r ᵥ* A⁻¹ := by
    rw [star_mulVec, star_star, hAi]
  have h1 : inner ℂ (A⁻¹ *ᵥ star r) v = r ⬝ᵥ v := by
    change (A *ᵥ v) ⬝ᵥ star (A⁻¹ *ᵥ star r) = _
    rw [hs, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have h3 : inner ℂ (A⁻¹ *ᵥ star r) (A⁻¹ *ᵥ star r) = r ⬝ᵥ (A⁻¹ *ᵥ star r) := by
    change (A *ᵥ (A⁻¹ *ᵥ star r)) ⬝ᵥ star (A⁻¹ *ᵥ star r) = _
    rw [hs, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm, dotProduct_mulVec]
  have h4 : inner ℂ v v = star v ⬝ᵥ (A *ᵥ v) := by
    change (A *ᵥ v) ⬝ᵥ star v = _
    rw [dotProduct_comm]
  have := inner_mul_inner_self_le (𝕜 := ℂ) (A⁻¹ *ᵥ star r) v
  rw [← inner_conj_symm v (A⁻¹ *ᵥ star r), h1, h3, h4] at this
  simpa [sq] using this

lemma wom_decomp {n : Type} [Fintype n] [DecidableEq n] (X A : Matrix n n ℂ) (hX : X.PosSemidef) :
    ∃ B : Matrix n n ℂ, (X * A⁻¹).trace = ∑ k, B k ⬝ᵥ (A⁻¹ *ᵥ star (B k)) ∧
      ∀ v, (star v ⬝ᵥ (X *ᵥ v)).re = ∑ k, ‖B k ⬝ᵥ v‖ ^ 2 := by
  have h0 : (0 : Matrix n n ℂ) ≤ CFC.sqrt X := CFC.sqrt_nonneg X
  have hB : (CFC.sqrt X).IsHermitian := h0.posSemidef.isHermitian
  have hBB : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  set B := CFC.sqrt X
  refine ⟨B, ?_, fun v => ?_⟩
  · rw [← hBB, Matrix.mul_assoc, trace_mul_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_mulVec]
    simp only [diag_apply, mul_apply, dotProduct, vecMul, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hB.apply k j, star_star]
  · have hw : star v ⬝ᵥ (X *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      rw [← hBB, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, hB.eq]
    rw [hw, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    norm_cast

lemma wom_key {n : Type} [Fintype n] [DecidableEq n] (X A : Matrix n n ℂ) (hX : X.PosSemidef)
    (hA : A.PosDef) :
    0 ≤ (X * A⁻¹).trace.re ∧ ∀ v, (star v ⬝ᵥ (X *ᵥ v)).re ≤
      (X * A⁻¹).trace.re * (star v ⬝ᵥ (A *ᵥ v)).re := by
  obtain ⟨B, htr, hq⟩ := wom_decomp X A hX
  have hk : ∀ k, 0 ≤ (B k ⬝ᵥ (A⁻¹ *ᵥ star (B k))).re := fun k => by
    simpa using hA.inv.posSemidef.re_dotProduct_nonneg (star (B k))
  rw [htr, Complex.re_sum]
  refine ⟨Finset.sum_nonneg fun k _ => hk k, fun v => ?_⟩
  rw [hq, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => wom_cs A hA (B k) v

lemma wom_point {n : Type} [Fintype n] [DecidableEq n] (X A : Matrix n n ℂ) (hX : X.PosSemidef)
    (hA : A.PosDef) (h : ¬ (A - X).PosSemidef) : 1 ≤ (X * A⁻¹).trace.re := by
  by_contra hlt
  push Not at hlt
  obtain ⟨-, hkey⟩ := wom_key X A hX hA
  apply h
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.1.sub hX.1) fun v => ?_
  refine Complex.nonneg_iff.2 ⟨?_, ((hA.1.sub hX.1).im_star_dotProduct_mulVec_self v).symm⟩
  have hp := hkey v
  have hq := hA.posSemidef.re_dotProduct_nonneg v
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
  change 0 ≤ (star v ⬝ᵥ A *ᵥ v).re at hq
  nlinarith

theorem solution {Ω n : Type} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix n n ℂ) (hX : ∀ ω, (X ω).PosSemidef)
    (hint : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (A : Matrix n n ℂ) (hA : A.PosDef) :
    (μ {ω | ¬ (A - X ω).PosSemidef}).toReal ≤
      (WildeQIT.Covering.expectation μ X * A⁻¹).trace.re := by
  rw [WildeQIT.Covering.expectation]
  set f : Ω → ℝ := fun ω => (X ω * A⁻¹).trace.re
  have hij : ∀ i j, Integrable (fun ω => (X ω i j * A⁻¹ j i).re) μ := fun i j =>
    ((hint i j).mul_const _).re
  have hf : ∀ ω, f ω = ∑ i, ∑ j, (X ω i j * A⁻¹ j i).re := fun ω => by
    show (X ω * A⁻¹).trace.re = _
    simp only [Matrix.trace, diag_apply, mul_apply, Complex.re_sum]
  have hfi : Integrable f μ := by
    rw [show f = _ from funext hf]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j
  have hE : ∫ ω, f ω ∂μ = ((Matrix.of fun i j => ∫ ω, X ω i j ∂μ) * A⁻¹).trace.re := by
    simp_rw [hf]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
    simp only [Matrix.trace, mul_apply, diag_apply, of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_mul_const]
    exact integral_re ((hint i j).mul_const _)
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (wom_key (X ω) A (hX ω) hA).1) hfi 1
  rw [one_mul, hE] at hM
  refine le_trans ?_ hM
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun ω hω => wom_point (X ω) A (hX ω) hA hω)
