-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLocal.scale_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:14.279513+00:00
-- url     : https://prove2.me/submissions/be9f37de-a50e-4af7-90ba-2057656e5529

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecond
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
open MeasureTheory GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal NNReal Convolution
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLocal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSLocal
theorem _root_.solution {f : F → ℂ} (hf : f ∈ schwartzBruhat F) (b : Fˣ) : (fun x => f (b * x)) ∈ schwartzBruhat F :=
  ⟨hf.1.comp_continuous (continuous_const.mul continuous_id),
    hf.2.comp_homeomorph (Homeomorph.mulLeft₀ (b : F) b.ne_zero)⟩
end GlobalTheory.CompanionTheory.RSLocal
