-- Prove2me | solution 1 for GlobalTheory.T.isMirabolicWhittakerStage_mul_invariant_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:35:02.400047+00:00
-- url     : https://prove2.me/submissions/68c500c7-2f7b-4de9-89ac-19ac2d2d7aca

import Mathlib
import Definitions.hex_ca.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageMulInvariantContinuous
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
import Definitions.hex_bc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageMulInvariantContinuousStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_GoodMul_good_mul_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
open GlobalTheory.MirTower GlobalTheory.CuspGeneric
open GroundTheory.Automorphic.FourierWhittaker (partialCoeff blockGL uGL)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a m : ℕ) (ψ : AddChar (Ad E) ℂ) (f c : GA E a → ℂ),
    Good ψ m f → Continuous c → (∀ γ : GL (Fin a) E, IsMir m γ → ∀ g, c (ratGL E a γ * g) = c g) →
    (∀ (r l : ℕ) (y : UnipotentBlockColumnIndex a r l → Ad E) (g : GA E a), c (blkU y * g) = c g) → Good ψ m (fun g => c g * f g) := by
  first | (exact @GlobalTheory.GoodMul.good_mul_invariant) | (exact GlobalTheory.GoodMul.good_mul_invariant) | (intros; apply GlobalTheory.GoodMul.good_mul_invariant  <;> assumption)
end _root_.GlobalTheory.T
