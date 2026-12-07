-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.succ_eq_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:30:16.3329+00:00
-- url     : https://prove2.me/submissions/867b55ed-2921-4a82-a568-62f67b9ad3f1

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
  [FiniteDimensional K V] {H : HermSpace K V} {r : ℕ}
theorem solution {r : ℕ} (a : Fin r) (h : a.val + 1 = r) : a.succ = Fin.last r := by 
  exact Fin.ext h
