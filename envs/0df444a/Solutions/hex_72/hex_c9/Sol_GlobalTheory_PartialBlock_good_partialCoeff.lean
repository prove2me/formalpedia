-- Prove2me | solution 1 for GlobalTheory.PartialBlock.good_partialCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:51:04.644866+00:00
-- url     : https://prove2.me/submissions/0baf6052-b179-4ada-8d36-46ef87dc5187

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
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_50.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolic
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolic
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_9c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalWhittakerCoeffEqIteratedColumnTransform
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Definitions.hex_58.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AugmentationLengthColengthBound
import Theorems.hex_07.hex_20.Thm_GlobalTheory_PartialBlock_good_top
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_fa.Thm_GlobalTheory_CuspRep_Generic_good_colT
import Theorems.hex_61.hex_7f.Thm_GlobalTheory_StdCharConductor_stdPsi_psi
import Theorems.hex_45.hex_28.Thm_GlobalTheory_WhitCols_colT_partialCoeff
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_ba.hex_b5.Thm_GroundTheory_Automorphic_FourierWhittaker_blockMat_apply
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_82.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_diagonal_blockGL
import Theorems.hex_96.hex_89.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
open GlobalTheory.MirTower GlobalTheory.CuspGeneric
open GroundTheory.Automorphic.FourierWhittaker (partialCoeff blockGL uGL)
noncomputable section
open GlobalTheory GlobalTheory.PartialBlock
open GroundTheory.Automorphic.FourierWhittaker (partialCoeff_self coe_blockGL blockMat_apply diagonal_blockGL)
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.PartialBlock
theorem _root_.solution {k : ℕ} {φ : GA E (k + 1) → ℂ} (hφ : Continuous φ)
    (hl : ∀ γ g, φ (ratGL E (k + 1) γ * g) = φ g)
    (hv : ∀ r, 0 < r → r ≤ k → ∀ g, avg (ratV E (UnipotentBlockColumnIndex (k + 1) r k)) (fun x => φ (blkU x * g)) = 0)
    {m : ℕ} (hm : m ≤ k) : Good (GlobalTheory.StdCharConductor.psi E) m (partialCoeff φ (m + 1)) := by
  induction hm using Nat.decreasingInduction with
  | self => rw [partialCoeff_self]; exact good_top hφ hl hv
  | of_succ m hm ih =>
    rw [← GlobalTheory.WhitCols.colT_partialCoeff hφ (fun γ _ g => hl γ g) (by omega : m + 1 < k + 1)]
    exact GlobalTheory.CuspRep.Generic.good_colT (GlobalTheory.StdCharConductor.stdPsi_psi E) (by omega) ih
end GlobalTheory.PartialBlock
