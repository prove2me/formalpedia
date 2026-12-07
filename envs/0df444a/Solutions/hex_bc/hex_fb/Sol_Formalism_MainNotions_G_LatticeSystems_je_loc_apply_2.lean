-- Prove2me | solution 2 for Formalism.MainNotions.G.LatticeSystems.je_loc_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:43:52.590047+00:00
-- url     : https://prove2.me/submissions/8b026e34-d727-4d18-a158-6b37dd686837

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
theorem solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (z : Pol G v) :
    je_loc G v A z = (∏ s, (je_g G v A s).det ^ (-(lamAt (G.P.lam0 v) s (Fin.last G.P.m)))) •
      blockAct G.Kf (fun s => (je_g G v A s)⁻¹) z := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
