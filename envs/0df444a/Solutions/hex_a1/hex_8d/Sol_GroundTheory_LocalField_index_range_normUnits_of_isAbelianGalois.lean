-- Prove2me | solution 1 for GroundTheory.LocalField.index_range_normUnits_of_isAbelianGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:32.829158+00:00
-- url     : https://prove2.me/submissions/4e368a24-dca6-4445-a054-5798874d369e

import Mathlib
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence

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
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] : (normUnits K L).range.index = Module.finrank K L := by
  rw [Subgroup.index, ← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr (localReciprocityAbelian L).toEquiv).symm
end GroundTheory.LocalField
