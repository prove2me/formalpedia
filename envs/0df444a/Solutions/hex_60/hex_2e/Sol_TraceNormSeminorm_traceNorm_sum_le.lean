-- Prove2me | solution 1 for TraceNormSeminorm.traceNorm_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:40:11.161665+00:00
-- url     : https://prove2.me/submissions/c768d7d1-1320-470a-bdc6-8f53e1e0127e

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_65.hex_a3.Def_BenyOreshkov_AQEC_stinespringMap
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

noncomputable section

namespace UPoly

universe u v

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {m : Type v} [Fintype m] [DecidableEq m]

theorem cfc_sqrt_eq (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = CFC.sqrt X := by
  have h : (0 : Matrix n n ℂ) ≤ X := hX.nonneg
  have e : cfc Real.sqrt X = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) X := by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  rw [e, ← cfc_nnreal_eq_real NNReal.sqrt X h, ← CFC.sqrt_eq_cfc]

/-- Bridge to the Type-0 `WildeQIT.traceNorm`, used only inside the transport. -/
theorem traceNorm_bridge0 {k : Type} [Fintype k] [DecidableEq k] (M : Matrix k k ℂ) :
    WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  rw [WildeQIT.traceNorm, QAlgorithms.traceNorm,
    cfc_sqrt_eq _ (Matrix.posSemidef_conjTranspose_mul_self M)]

theorem submatrix_conjTranspose (M : Matrix n n ℂ) (e : m ≃ n) :
    (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := by
  ext i j; simp [Matrix.conjTranspose_apply]

theorem trace_submatrix_equiv (M : Matrix n n ℂ) (e : m ≃ n) :
    (M.submatrix e e).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => M j j)

theorem sqrt_submatrix_equiv (A : Matrix n n ℂ) (hA : A.PosSemidef) (e : m ≃ n) :
    CFC.sqrt (A.submatrix e e) = (CFC.sqrt A).submatrix e e := by
  have hS : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsub : ((CFC.sqrt A).submatrix e e).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv e).mpr hS
  refine CFC.sqrt_unique ?_ hsub.nonneg
  rw [Matrix.submatrix_mul_equiv (CFC.sqrt A) (CFC.sqrt A) e e e,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- **Trace norm is invariant under reindexing, across universes.** -/
theorem traceNorm_submatrix_equiv (M : Matrix n n ℂ) (e : m ≃ n) :
    QAlgorithms.traceNorm (M.submatrix e e) = QAlgorithms.traceNorm M := by
  have hcj : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hmul : (M.submatrix e e)ᴴ * (M.submatrix e e) = (Mᴴ * M).submatrix e e := by
    rw [hcj, Matrix.submatrix_mul_equiv Mᴴ M e e e]
  have hA : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  rw [QAlgorithms.traceNorm, QAlgorithms.traceNorm, hmul,
    cfc_sqrt_eq _ ((Matrix.posSemidef_submatrix_equiv e).mpr hA),
    cfc_sqrt_eq _ hA, sqrt_submatrix_equiv _ hA e, trace_submatrix_equiv]

theorem unitary_submatrix {U : Matrix n n ℂ} (e : m ≃ n)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U.submatrix e e ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [Matrix.star_eq_conjTranspose]
  have h1 : (U.submatrix e e)ᴴ * (U.submatrix e e) = (Uᴴ * U).submatrix e e := by
    rw [submatrix_conjTranspose, Matrix.submatrix_mul_equiv Uᴴ U e e e]
  have hUU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [h1, hUU]
  ext i j; simp [Matrix.one_apply, Matrix.submatrix_apply]

theorem contraction_submatrix {A : Matrix n n ℂ} (e : m ≃ n) (h : Aᴴ * A ≤ 1) :
    (A.submatrix e e)ᴴ * (A.submatrix e e) ≤ 1 := by
  have hc : (A.submatrix e e)ᴴ * (A.submatrix e e) = (Aᴴ * A).submatrix e e := by
    rw [submatrix_conjTranspose, Matrix.submatrix_mul_equiv Aᴴ A e e e]
  rw [hc]
  have h1 : ((1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have h2 : (((1 : Matrix n n ℂ) - Aᴴ * A).submatrix e e).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv e).mpr h1
  have h3 : ((1 : Matrix m m ℂ) - (Aᴴ * A).submatrix e e).PosSemidef := by
    have : ((1 : Matrix n n ℂ) - Aᴴ * A).submatrix e e
        = (1 : Matrix m m ℂ) - (Aᴴ * A).submatrix e e := by
      ext i j; simp [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply]
    rwa [this] at h2
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr h3)

theorem trace_mul_submatrix (X U : Matrix n n ℂ) (e : m ≃ n) :
    (X.submatrix e e * U.submatrix e e).trace = (X * U).trace := by
  rw [Matrix.submatrix_mul_equiv X U e e e, trace_submatrix_equiv]

theorem submatrix_symm_cancel (U : Matrix m m ℂ) (e : m ≃ n) :
    (U.submatrix e.symm e.symm).submatrix e e = U := by
  rw [Matrix.submatrix_submatrix]
  simp [Equiv.symm_comp_self]

/-- **Trace-norm duality, transported to an arbitrary universe.** -/
theorem traceNorm_dual_upoly (X : Matrix n n ℂ) :
    IsGreatest {t : ℝ | ∃ U ∈ Matrix.unitaryGroup n ℂ, t = ‖(X * U).trace‖}
        (QAlgorithms.traceNorm X)
      ∧ ∀ A : Matrix n n ℂ, Aᴴ * A ≤ 1 → ‖(X * A).trace‖ ≤ QAlgorithms.traceNorm X := by
  classical
  set e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm with he
  set X' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := X.submatrix e e with hX'
  have hdual := BenyOreshkov.AQEC.traceNorm_dual X'
  have htn : WildeQIT.traceNorm X' = QAlgorithms.traceNorm X := by
    rw [traceNorm_bridge0, hX', traceNorm_submatrix_equiv]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨U', hU', heq⟩ := hdual.1.1
    refine ⟨U'.submatrix e.symm e.symm, unitary_submatrix e.symm hU', ?_⟩
    rw [← htn, heq, ← trace_mul_submatrix X (U'.submatrix e.symm e.symm) e,
      submatrix_symm_cancel U' e, ← hX']
  · rintro t ⟨U, hU, rfl⟩
    rw [← htn, ← trace_mul_submatrix X U e, ← hX']
    exact hdual.1.2 ⟨U.submatrix e e, unitary_submatrix e hU, rfl⟩
  · intro A hA
    rw [← htn, ← trace_mul_submatrix X A e, ← hX']
    exact hdual.2 (A.submatrix e e) (contraction_submatrix e hA)

end UPoly

namespace TN

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A unitary is a contraction. -/
theorem unitary_contraction {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ * U ≤ 1 := le_of_eq (Matrix.mem_unitaryGroup_iff'.mp hU)

/-- **The trace norm satisfies the triangle inequality.** -/
theorem traceNorm_add_le (M N : Matrix n n ℂ) :
    QAlgorithms.traceNorm (M + N) ≤ QAlgorithms.traceNorm M + QAlgorithms.traceNorm N := by
  obtain ⟨U, hU, hUeq⟩ := (UPoly.traceNorm_dual_upoly (M + N)).1.1
  have hc := unitary_contraction hU
  have h1 := (UPoly.traceNorm_dual_upoly M).2 U hc
  have h2 := (UPoly.traceNorm_dual_upoly N).2 U hc
  rw [hUeq, Matrix.add_mul, Matrix.trace_add]
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

end TN

namespace LIB

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem traceNorm_zero : QAlgorithms.traceNorm (0 : Matrix n n ℂ) = 0 := by
  simp [QAlgorithms.traceNorm, cfc_zero]

/-- Iterated triangle inequality for the trace norm. -/
theorem traceNorm_sum_le {K : Type*} (s : Finset K) (f : K → Matrix n n ℂ) :
    QAlgorithms.traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, QAlgorithms.traceNorm (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [traceNorm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (TN.traceNorm_add_le _ _) (by linarith)

end LIB


theorem solution {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    (s : Finset K) (f : K → Matrix n n ℂ) :
    QAlgorithms.traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, QAlgorithms.traceNorm (f k) :=
  LIB.traceNorm_sum_le s f

end
