-- Prove2me | solution 1 for IRLSM.Convergence.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:12.028832+00:00
-- url     : https://prove2.me/submissions/83c1a4e6-349f-4d1c-81b4-bb80189a3808

import Mathlib
import Definitions.hex_9f.hex_98.Def_IRLSM_Convergence_Algorithm

open HighDimStat.MatrixRank IRLSM.Convergence Filter
open Matrix hiding J
open scoped Topology Matrix.Norms.Operator

private lemma traceInner_eq_trace_mul_transpose {n p : ℕ}
    (A B : Matrix (Fin n) (Fin p) ℝ) :
    traceInner A B = trace (A * Bᵀ) := by
  simp only [traceInner, trace, diag_apply, Matrix.mul_apply, transpose_apply]

private lemma frobenius_sq_eq_trace {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    frobeniusNorm A ^ 2 = trace (A * Aᵀ) := by
  rw [← traceInner_eq_trace_mul_transpose, frobeniusNorm, Real.sq_sqrt (by positivity)]
  simp only [traceInner, sq]

private lemma J_eq_trace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.IsHermitian)
    (hpos : spectrum ℝ A ⊆ Set.Ioi 0) :
    J X A = (1 / 2) * trace (X * Xᵀ * A + A⁻¹) := by
  have hs : (cfc Real.sqrt A).IsHermitian := cfc_predicate Real.sqrt A
  have hsq : cfc Real.sqrt A ^ 2 = A := by
    rw [← cfc_pow Real.sqrt 2 A Real.continuous_sqrt.continuousOn ha.isSelfAdjoint]
    exact (cfc_congr (g := id) fun x hx => Real.sq_sqrt (le_of_lt (hpos hx))).trans
      (cfc_id ℝ A ha.isSelfAdjoint)
  rw [J, frobenius_sq_eq_trace, frobenius_sq_eq_trace, trace_add, transpose_mul,
    (isHermitian_iff_isSymm.mp hs).eq, (isHermitian_iff_isSymm.mp hs.inv).eq,
    ← Matrix.mul_assoc, Matrix.mul_assoc (cfc Real.sqrt A) X Xᵀ, trace_mul_cycle,
    ← sq, hsq, trace_mul_comm A, ← sq, Matrix.inv_pow', hsq]

private lemma eventually_positive_spectrum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) : ∀ᶠ A in 𝓝 W, spectrum ℝ A ⊆ Set.Ioi 0 := by
  have hpos : spectrum ℝ W ⊆ Set.Ioi 0 := by
    rw [hW.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hW.eigenvalues_pos i
  exact ((upperHemicontinuous_spectrum ℝ _).upperHemicontinuousAt W _
    (isOpen_Ioi.mem_nhdsSet.mpr hpos)).mono fun _ => subset_of_mem_nhdsSet

private lemma matrix_inverse_deriv {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {W V : Matrix (Fin n) (Fin n) ℝ} (hf : HasDerivAt f V 0)
    (hzero : f 0 = W) (hu : IsUnit W) :
    HasDerivAt (fun h => (f h)⁻¹) (-(W⁻¹ * V * W⁻¹)) 0 := by
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt_of_eq 0 hf
    (hu.unit_spec.trans hzero.symm)
  simpa only [Function.comp_def, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.coe_units_inv, IsUnit.unit_spec,
    Matrix.nonsing_inv_eq_ringInverse] using! hinv

private lemma matrix_trace_deriv {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hf : HasDerivAt f V 0) :
    HasDerivAt (fun h => trace (f h)) (trace V) 0 :=
  (traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf

theorem solution {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (hnp : n ≤ p) (hW : W.PosDef) :
    ∀ V : Matrix (Fin n) (Fin n) ℝ, V.IsHermitian →
      HasDerivAt (fun h : ℝ => J X (W + h • V))
        ((1 / 2) * traceInner (X * Xᵀ - W⁻¹ ^ 2) V) 0 := by
  clear hnp -- The trace computation holds for any number of columns.
  intro V hV
  have hd : HasDerivAt (fun h : ℝ => W + h • V) V 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add W
  have hi := matrix_inverse_deriv hd (by simp) hW.isUnit
  have ht := (matrix_trace_deriv ((hd.const_mul (X * Xᵀ)).fun_add hi)).const_mul (1 / 2 : ℝ)
  rw [trace_add, trace_neg, trace_mul_cycle W⁻¹ V W⁻¹, ← sq, ← sub_eq_add_neg,
    ← trace_sub, ← Matrix.sub_mul] at ht
  rw [traceInner_eq_trace_mul_transpose, (isHermitian_iff_isSymm.mp hV).eq]
  apply ht.congr_of_eventuallyEq
  have hlim : Tendsto (fun h : ℝ => W + h • V) (𝓝 0) (𝓝 W) := by
    simpa only [zero_smul, add_zero] using! hd.continuousAt.tendsto
  filter_upwards [hlim.eventually (eventually_positive_spectrum hW)] with h hh
  exact J_eq_trace X _ (hW.isHermitian.add (hV.smul (IsSelfAdjoint.all h))) hh
