-- Prove2me | solution 1 for Formalism.MainNotions.J.good_twists_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:59:41.753962+00:00
-- url     : https://prove2.me/submissions/dfe45b74-1e02-401c-aa16-47b87b643b9f

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_e5.hex_95.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (N : NChoice D) (I : Formalism.MainNotions.TwIn D) (h : Formalism.MainNotions.TwGoodAt D N I) :
    Formalism.MainNotions.LocalQuadraticParts.TwistConductorsSplit D N := by
  classical
  intro w hw v hv
  obtain ⟨hs, hd, -⟩ := (h w hw).2.1
  refine ⟨(hs v hv).1, fun hp => ?_⟩
  have h0 : v ∈ D.ntw.S0 (N.twI w) := by
    have h1 := D.ntw.twistExcludedPlaces_contains_residueChar (N.twI w)
    rw [N.twI_l w] at h1
    exact_mod_cast h1 hp
  exact Finset.disjoint_left.mp hd hv (Finset.mem_union_left _ h0)
end Formalism.MainNotions.J
