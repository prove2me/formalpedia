-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_pow_le_card_coindRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:16.15197+00:00
-- url     : https://prove2.me/submissions/9765746c-9288-4f60-840e-26a1dfdfcb3a

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Theorems.hex_96.hex_9d.Thm_GroundTheory_ProfCoh_coindOfFun_injective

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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {H : OpenSubgroup G} [(H : Subgroup G).Normal]
    {M : Rep.{u} k G} [Finite M] [Finite (G ⧸ (H : Subgroup G))] :
    Nat.card M ^ Nat.card (G ⧸ (H : Subgroup G)) ≤ Nat.card (coindRes H M) := by
  have : Finite (Rep.res (H : Subgroup G).subtype M) := inferInstanceAs (Finite M)
  have : Finite (coindRes H M) := finite_coind H (Rep.res (H : Subgroup G).subtype M)
  rw [← Nat.card_fun]
  exact Nat.card_le_card_of_injective _ coindOfFun_injective
end GroundTheory.ProfCoh
