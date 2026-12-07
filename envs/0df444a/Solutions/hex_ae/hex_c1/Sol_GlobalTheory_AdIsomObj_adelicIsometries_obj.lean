-- Prove2me | solution 1 for GlobalTheory.AdIsomObj.adelicIsometries_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:22.79263+00:00
-- url     : https://prove2.me/submissions/2b579199-1016-407b-a89a-e5c1d1c5d30e

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometries
import Definitions.hex_b9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometriesObj
import Theorems.hex_b9.hex_36.Thm_GlobalTheory_AdIsom_adelicIsometries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdIsomObj
namespace GlobalTheory.AdIsomObj
theorem _root_.solution (D : D7) : GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.AdelicIsometries D :=
  GlobalTheory.AdIsom.adelicIsometries D
end GlobalTheory.AdIsomObj
