-- Prove2me | solution 1 for GroundTheory.LocalField.restrictAb_localArtinMap_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:15:03.584801+00:00
-- url     : https://prove2.me/submissions/1c163775-c561-4050-af9e-f3a06db96b97

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Theorems.hex_51.hex_bf.Thm_GroundTheory_LocalField_localArtinMap_apply
import Theorems.hex_05.hex_ae.Thm_GroundTheory_LocalField_restrictAb_topologicalAbelianizationEquiv
import Theorems.hex_81.hex_14.Thm_GroundTheory_LocalField_restrictNormal_eq_frobenius_of_mk_eq_localReciprocityLimit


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
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution {π : Kˣ} (hπ : ord (π : K) = 1) :
    restrictAb (maximalUnramifiedExtension K Ω) maximalUnramifiedExtension_le_maximalAbelianExtension
      (localArtinMap K Ω π) = maximalUnramifiedExtensionFrobenius K Ω := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (localReciprocityLimit K Ω π)
  rw [localArtinMap_apply, ← hg, restrictAb_topologicalAbelianizationEquiv]
  exact restrictNormal_eq_frobenius_of_mk_eq_localReciprocityLimit hπ hg
end GroundTheory.LocalField
