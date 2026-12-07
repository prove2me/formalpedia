-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFDual.ZRho.continuous_Atau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:23.41341+00:00
-- url     : https://prove2.me/submissions/43297b29-2631-4e3b-8449-622fdb3ee82e

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_8a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFinitePlaneMeasure
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Theorems.hex_26.hex_43.Thm_GlobalTheory_CompanionTheory_LFDual_ZRho_continuous_mp
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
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
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel
open Ad3 Ad3.LFS GlobalTheory.CompanionTheory.LFDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFDual GlobalTheory.CompanionTheory.LFDual.ZRho
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFDual.ZRho
theorem _root_.solution {f : F → ℂ} {c : Fˣ →* ℂˣ} (hf : Continuous f) (hc : IsUnit1 c) (s lam : ℂ) :
    Continuous (Atau f c s lam) := by
  unfold Atau
  exact ((hf.comp Units.continuous_val).mul
    (Units.continuous_val.comp hc.1.inv)).mul (continuous_mp _)
end GlobalTheory.CompanionTheory.LFDual.ZRho
