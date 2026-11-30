-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jm_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:34:19.141781+00:00
-- url     : https://prove2.me/submissions/9864bc66-c702-4bcf-8d1f-1e6f363884d9

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {O Kf V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf] [AddCommGroup V] [Module Kf V] [Module O V] [IsScalarTower O Kf V]
include Kf
omit [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (c : O) (hc : c ≠ 0) (x : V) (h : c • x = 0) : x = 0 := by
  have ha : algebraMap O Kf c ≠ 0 := fun h0 => hc (IsFractionRing.injective O Kf (by rw [h0, map_zero]))
  rw [← algebraMap_smul Kf c x] at h
  exact (smul_eq_zero.1 h).resolve_left ha
end Formalism.MainNotions.G.LatticeSystems
