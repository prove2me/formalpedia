-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.succ_eq_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:45:57.544557+00:00
-- url     : https://prove2.me/submissions/2b074f07-c127-404e-9ec6-d04f1aa38bf2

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
theorem solution {r : ℕ} (a : Fin r) (h : a.val + 1 < r) :
    a.succ = (⟨a.val + 1, h⟩ : Fin r).castSucc := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
