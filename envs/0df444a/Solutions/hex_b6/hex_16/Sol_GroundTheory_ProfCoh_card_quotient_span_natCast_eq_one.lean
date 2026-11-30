-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_quotient_span_natCast_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:35:19.356309+00:00
-- url     : https://prove2.me/submissions/66621c2e-f1bb-4131-b3ad-082fcd2e530e

import Mathlib
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_69.hex_93.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount
import Theorems.hex_b2.hex_64.Thm_GroundTheory_ProfCoh_card_quotient_span_eq_one_of_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    Nat.card (𝒪[K] ⧸ Ideal.span {(m : 𝒪[K])}) = 1 := by
  apply card_quotient_span_eq_one_of_isUnit
  by_contra h
  apply hm
  rw [← map_natCast (IsLocalRing.residue 𝒪[K]), IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalRing.mem_maximalIdeal _).2 h
end GroundTheory.ProfCoh
