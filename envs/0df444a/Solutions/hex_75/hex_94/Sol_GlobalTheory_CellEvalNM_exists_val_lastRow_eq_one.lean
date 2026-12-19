-- Prove2me | solution 1 for GlobalTheory.CellEvalNM.exists_val_lastRow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:49:53.437167+00:00
-- url     : https://prove2.me/submissions/da96c321-450c-48d3-8a7c-ba02349b5350

import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_56.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellLintegral
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_95.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGlobalWhittakerCoefficientGLAdeles
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsuppVanishingOnEquivComplProd
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_ef.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMulSupSFinGL
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SuperDiagBlockGL
import Definitions.hex_ed.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicDiagonalUniformizerCommuteOfOneOff
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicDiagonalUniformizerEqProdLocalDiagonal
import Definitions.hex_63.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdelicAbsDetPowDiagonalUniformizerMul
import Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfNotAntitoneInt
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Definitions.hex_42.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCutOperatorTransferAdelicWhittaker
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
import Definitions.hex_43.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedIntegrandMeasurableInvariantBounded
import Definitions.hex_1c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergLocalTermEqSphericalWhittakerProduc
import Definitions.hex_79.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsValLastRowEqOne
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_f1.hex_41.Thm_GlobalTheory_HenQ_Basic_mem_KGL_iff
import Theorems.hex_cc.hex_b1.Thm_GlobalTheory_LFun_SplitTie_mem_KGL_iff
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_ba.hex_b5.Thm_GroundTheory_Automorphic_FourierWhittaker_blockMat_apply
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CellEvalNM
open GroundTheory.Automorphic.FourierWhittaker (blockGL blockMat blockMat_apply coe_blockGL)
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CellEvalNM
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) {m : ℕ} {k : GL (Fin (m + 1)) (w.adicCompletion E)}
    (hk : k ∈ KGL w (m + 1)) : ∃ j, Valued.v ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) (w.adicCompletion E)) (Fin.last m) j) = 1 := by
  rw [GlobalTheory.HenQ.Basic.mem_KGL_iff] at hk
  by_contra hne
  push_neg at hne
  have hlt : ∀ j, Valued.v ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) (w.adicCompletion E)) (Fin.last m) j) < 1 :=
    fun j => lt_of_le_of_ne (hk.1 _ _) (hne j)
  have h1 : ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) (w.adicCompletion E)) * ((k⁻¹ : GL (Fin (m + 1)) (w.adicCompletion E)) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) (w.adicCompletion E))) (Fin.last m) (Fin.last m) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have h2 : Valued.v (∑ j, (k : Matrix (Fin (m + 1)) (Fin (m + 1)) (w.adicCompletion E)) (Fin.last m) j *
      ((k⁻¹ : GL (Fin (m + 1)) (w.adicCompletion E)) : Matrix (Fin (m + 1)) (Fin (m + 1)) (w.adicCompletion E)) j (Fin.last m)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul]
    calc _ ≤ Valued.v ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) (w.adicCompletion E)) (Fin.last m) j) * 1 :=
          by gcongr; exact hk.2 _ _
      _ < 1 := by rw [mul_one]; exact hlt j
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2
end GlobalTheory.CellEvalNM
