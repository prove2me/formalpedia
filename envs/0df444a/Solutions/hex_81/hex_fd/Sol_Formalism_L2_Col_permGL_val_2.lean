-- Prove2me | solution 2 for Formalism.L2.Col.permGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:57.538884+00:00
-- url     : https://prove2.me/submissions/0b3dc40f-3091-4484-99a9-6281fd60bf53

import Mathlib
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Col
open Matrix
variable (R : Type) [CommRing R] {n : ℕ}
theorem solution (s : Equiv.Perm (Fin n)) : ((permGL R s : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = pM R s := by 
  rfl
