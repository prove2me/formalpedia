-- Prove2me | solution 1 for GroundTheory.LocalField.ltSeries_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:00:06.021145+00:00
-- url     : https://prove2.me/submissions/777a1dcb-38ef-4907-a875-bbc527a2ce87

import Mathlib
import Definitions.hex_b0.hex_6f.Def_GroundTheory_LocalFields_LubinTateReciprocity_RootEval
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint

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
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
variable (hπ : Irreducible π)
variable (B : Type*) [CommRing B] [Algebra 𝒪[K] B]
variable {B}
namespace GroundTheory.LocalField
theorem _root_.solution : ltSeries hπ B 1 = X := by
  rw [ltSeries, lubinTateHom_self_one, Hom.toPowerSeries_id, map_X]
end GroundTheory.LocalField
