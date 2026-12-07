-- Prove2me | solution 2 for Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:53.516967+00:00
-- url     : https://prove2.me/submissions/71dc4f50-0f1f-4888-b86e-40006d457d05

import Definitions.hex_7d.hex_54.Def_Formalism_GaloisIrreducibility_Statement
import Definitions.hex_35.hex_46.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_OneNonUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GaloisIrreducibility
open Matrix
open Formalism.GaloisIrreducibility.BorderedIndexCases
variable {R : Type} [CommRing R]
theorem solution {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    bord M i.succ j.succ = M i j := by 
  rfl
