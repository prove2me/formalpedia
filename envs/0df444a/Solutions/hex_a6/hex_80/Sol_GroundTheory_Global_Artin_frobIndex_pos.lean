-- Prove2me | solution 1 for GroundTheory.Global.Artin.frobIndex_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:46.100958+00:00
-- url     : https://prove2.me/submissions/25da9d18-21d0-4c83-a8e7-0a2675b47720

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Theorems.hex_9d.hex_87.Thm_GroundTheory_Global_Artin_card_mul_card_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
namespace GroundTheory.Global.Artin
theorem _root_.solution {G : Type*} [Group G] [Finite G] {H D I : Subgroup G} (hID : I ≤ D)
    [(I.subgroupOf D).Normal] (x : G) : 0 < frobIndex H D I x := by
  have h := card_mul_card_eq (H := H) hID x
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [h0, zero_mul, zero_mul] at h
  exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne' h
end GroundTheory.Global.Artin
