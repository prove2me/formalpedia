-- Prove2me | solution 1 for GlobalTheory.RSCell.CptMod.row_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:18:12.348013+00:00
-- url     : https://prove2.me/submissions/6697bca1-08a9-4d26-9c1f-f8e3211fa286

import Mathlib
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Definitions.hex_75.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinset
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_0f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellDecompositionLatticeIntegralUnfolding
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal nonZeroDivisors Classical
noncomputable section
open GlobalTheory GlobalTheory.RSCell GlobalTheory.RSCell.CptMod
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.RSCell.CptMod
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} {A B : GL (Fin n) R} {i : Fin n}
    (h : (A : Matrix (Fin n) (Fin n) R) i = (B : Matrix (Fin n) (Fin n) R) i) :
    ((A * B⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i = (1 : Matrix (Fin n) (Fin n) R) i := by
  funext j
  rw [Units.val_mul, Matrix.mul_apply, h, ← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
end GlobalTheory.RSCell.CptMod
