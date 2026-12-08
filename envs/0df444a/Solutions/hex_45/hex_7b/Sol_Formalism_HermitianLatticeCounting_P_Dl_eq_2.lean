-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.Dl_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:34:52.800461+00:00
-- url     : https://prove2.me/submissions/96d90911-bb74-4780-a315-b79fab6804a5

import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HermitianLatticeCounting.S6
open scoped BigOperators
open Matrix
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
variable {K : Type} [Field K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ}
theorem solution (F F' : FlagD H r) (l : ℕ) (hl : l ≤ r + 1) :
    Dl F F' l hl = (Matrix.of fun a b : Fin l => H.B (F.e (Fin.castLE hl a)) (F'.e (Fin.castLE hl b))).det := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
