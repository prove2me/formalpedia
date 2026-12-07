-- Prove2me | solution 2 for Formalism.MainNotions.G.LatticeSystems.je_locV_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:09:12.505201+00:00
-- url     : https://prove2.me/submissions/06d9d49f-67e7-48f3-9904-b70755194d6d

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
theorem solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (x : Vsp G.Kf (G.P.lam0 v)) : ((je_locV G v A x : Vsp G.Kf (G.P.lam0 v)) : Pol G v) = je_loc G v A x := by 
  rfl
