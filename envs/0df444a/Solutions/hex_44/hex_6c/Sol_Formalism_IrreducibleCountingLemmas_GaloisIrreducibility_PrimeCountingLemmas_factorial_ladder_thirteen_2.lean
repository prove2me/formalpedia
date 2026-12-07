-- Prove2me | solution 2 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.PrimeCountingLemmas.factorial_ladder_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:03.270588+00:00
-- url     : https://prove2.me/submissions/0c7068ec-227f-4889-a60d-72aadbeae24c

import Mathlib
import Definitions.hex_48.hex_7c.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisIrreducibility
import Definitions.hex_3e.hex_b1.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeRecipSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Nat
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
open Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.PrimeCountingLemmas
theorem solution : ladder 1000000000 (Nat.factorial 13) 13 196 60 100 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
