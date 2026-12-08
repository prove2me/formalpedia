-- Prove2me | solution 3 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.PrimeCountingLemmas.factorial_ladder_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:40.60252+00:00
-- url     : https://prove2.me/submissions/1a274ec8-626a-4094-94da-23daf1953706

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ladder; try unfold Nat.factorial; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
