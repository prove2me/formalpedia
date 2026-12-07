-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThreeC.joint_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:42.794484+00:00
-- url     : https://prove2.me/submissions/c3b70d99-5505-4331-b5f4-7e48842d9101

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Definitions.hex_da.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentThird
import Theorems.hex_14.hex_f2.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_vec
import Theorems.hex_e4.hex_39.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_sq_int
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThreeC
variable {A : (Fin 2 → ℂ) → ℂ} {C : ℝ} {W : ℂ → ℂ}
namespace GlobalTheory.CompanionTheory.PerUThreeC
theorem _root_.solution (hA : StronglyMeasurable A) (hb : ∀ a b : ℂ, ‖A ![a, b]‖ ≤ C * (dd a ^ 2 * dd b ^ 2))
    (hWm : AEStronglyMeasurable W volume) (hW : Integrable fun w => ‖W w‖ * dd w ^ 2) :
    Integrable (fun p : ℂ × ℂ => W p.2 * A ![p.1, p.2]) := by
  have hd := (dd_sq_int.mul_prod hW).const_mul C
  refine hd.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · have h1 : AEStronglyMeasurable (fun p : ℂ × ℂ => W p.2) (volume.prod volume) :=
      hWm.comp_snd
    have h2 : StronglyMeasurable (fun p : ℂ × ℂ => A ![p.1, p.2]) :=
      hA.comp_measurable continuous_vec.measurable
    exact h1.mul h2.aestronglyMeasurable
  · rw [norm_mul]
    have e := hb p.1 p.2
    calc ‖W p.2‖ * ‖A ![p.1, p.2]‖ ≤ ‖W p.2‖ * (C * (dd p.1 ^ 2 * dd p.2 ^ 2)) := by gcongr
      _ = _ := by ring
end GlobalTheory.CompanionTheory.PerUThreeC
