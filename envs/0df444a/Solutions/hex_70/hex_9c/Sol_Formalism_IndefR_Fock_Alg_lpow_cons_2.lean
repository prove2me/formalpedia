-- Prove2me | solution 2 for Formalism.IndefR.Fock.Alg.lpow_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:24.317311+00:00
-- url     : https://prove2.me/submissions/13ee0a92-d472-4af7-84c7-c2ae65fe6437

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
theorem solution (j : ι) (l : List ι) : lpow aP (j :: l) v = aP j (lpow aP l v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
