-- Prove2me | solution 1 for Formalism.L2.G.Pend.repC_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:57.053332+00:00
-- url     : https://prove2.me/submissions/68dc9f84-6720-4e0b-af59-f8a2d905cee9

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Theorems.hex_45.hex_49.Thm_Formalism_L2_G_Pend_can_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P)
namespace Formalism.L2.G.Pend
theorem _root_.solution (h : C.FinClasses) {L0 : P.Tup} (h0 : L0 ∈ repC C h) : P.IsLatTup L0 := by
  obtain ⟨L, hL, rfl⟩ := (mem_repC C h L0).mp h0
  exact can_lat C ((Classical.choose_spec h).1 L hL)
end Formalism.L2.G.Pend
