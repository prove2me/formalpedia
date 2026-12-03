-- Prove2me | solution 1 for GroundTheory.LocalField.restrictAb_localArtinMap_of_le_maximalUnramifiedExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:40.737655+00:00
-- url     : https://prove2.me/submissions/e539380c-9fbb-4d61-814c-b2a00327ca6e

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Theorems.hex_36.hex_2a.Thm_GroundTheory_LocalField_restrictAb_localArtinMap
import Theorems.hex_74.hex_f0.Thm_GroundTheory_LocalField_isAbelianGalois_of_le_maximalAbelianExtension
import Theorems.hex_fd.hex_7d.Thm_GroundTheory_LocalField_localReciprocity_symm_mk_of_le_maximalUnramifiedExtension
import Theorems.hex_17.hex_9d.Thm_GroundTheory_LocalField_of_localReciprocityAbelian_symm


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
theorem _root_.solution (L : IntermediateField K Ω)
    [FiniteDimensional K L] [IsGalois K L] (hL : L ≤ maximalUnramifiedExtension K Ω) (x : Kˣ) :
    restrictAb L (hL.trans maximalUnramifiedExtension_le_maximalAbelianExtension) (localArtinMap K Ω x) =
      unramifiedFrobenius K Ω L ^ ord (x : K) := by
  have := isAbelianGalois_of_le_maximalAbelianExtension L
    (hL.trans maximalUnramifiedExtension_le_maximalAbelianExtension)
  apply (bijective_abelianizationOf L).1
  rw [restrictAb_localArtinMap, of_localReciprocityAbelian_symm,
    localReciprocity_symm_mk_of_le_maximalUnramifiedExtension L hL, map_zpow]
end GroundTheory.LocalField
