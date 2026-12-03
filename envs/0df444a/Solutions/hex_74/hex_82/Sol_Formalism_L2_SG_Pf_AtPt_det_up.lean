-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.det_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:21:57.967027+00:00
-- url     : https://prove2.me/submissions/d2a59956-651b-4f2f-95b7-056ea10d58d6

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] {n : ℕ}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution {m : ℕ} {U : Matrix (Fin m) (Fin m) R} (hU : IsUp U) : U.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hij => hU.2 j i hij)]
  exact Finset.prod_eq_one fun i _ => hU.1 i
end Formalism.L2.SG.Pf.AtPt
