-- Prove2me | solution 1 for GlobalTheory.Published.rayClassFieldSt_iff_artinIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:13:10.548356+00:00
-- url     : https://prove2.me/submissions/1c361618-3552-41ba-ab9f-d2d901a57d93

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofinite
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobenius
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTop
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Theorems.hex_b9.hex_53.Thm_GlobalTheory_RayFieldCompare_rayField_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution : RayClassFieldSt ↔
    ∀ (K : Type) [Field K] [NumberField K] (𝔪 : Ideal (𝓞 K)), 𝔪 ≠ ⊥ →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), IsAbelianGalois K L ∧
        ∃ Art : GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals.RayClassGroup 𝔪 ≃* (L ≃ₐ[K] L),
          ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (h : ¬ 𝔭.asIdeal ∣ 𝔪),
            UnramIn L 𝔭 ∧ IsFrob L 𝔭 (Art (GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals.primeClass 𝔪 𝔭 h)) :=
  GlobalTheory.RayFieldCompare.rayField_iff
end GlobalTheory.Published
