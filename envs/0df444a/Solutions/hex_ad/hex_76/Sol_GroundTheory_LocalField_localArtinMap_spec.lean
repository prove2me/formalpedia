-- Prove2me | solution 1 for GroundTheory.LocalField.localArtinMap_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:36:52.735325+00:00
-- url     : https://prove2.me/submissions/40c1d09b-f682-4f36-a150-a45d58f2ab68

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_79.hex_20.Def_GroundTheory_LocalFields_LocalArtinCompletion
import Definitions.hex_63.hex_ce.Def_GroundTheory_LocalFields_LocalArtinFunctoriality
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Theorems.hex_95.hex_00.Thm_GroundTheory_LocalField_continuous_localArtinMap
import Theorems.hex_45.hex_e0.Thm_GroundTheory_LocalField_ker_restrictAb_localArtinMap
import Theorems.hex_63.hex_6e.Thm_GroundTheory_LocalField_restrictAb_localArtinMap_uniformizer
import Theorems.hex_21.hex_94.Thm_GroundTheory_LocalField_surjective_restrictAb_localArtinMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution :
    Continuous (localArtinMap K Ω) ∧
      (∀ π : Kˣ, ord (π : K) = 1 →
        restrictAb (maximalUnramifiedExtension K Ω) maximalUnramifiedExtension_le_maximalAbelianExtension
          (localArtinMap K Ω π) = maximalUnramifiedExtensionFrobenius K Ω) ∧
      ∀ (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L],
        ((restrictAb L (le_maximalAbelianExtension L)).comp (localArtinMap K Ω)).ker =
            (normUnits K L).range ∧
          Function.Surjective ((restrictAb L (le_maximalAbelianExtension L)).comp (localArtinMap K Ω)) :=
  ⟨continuous_localArtinMap, fun _ hπ => restrictAb_localArtinMap_uniformizer hπ,
    fun L _ _ => ⟨ker_restrictAb_localArtinMap L, surjective_restrictAb_localArtinMap L⟩⟩
end GroundTheory.LocalField
