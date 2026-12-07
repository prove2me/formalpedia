-- Prove2me | solution 2 for DeciSigma1.Words.retainedCount_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:02.155516+00:00
-- url     : https://prove2.me/submissions/69e690c1-ad88-4414-bb98-8d4d2708b0d5

module
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Order.Interval.Finset.Nat
public import Definitions.hex_02.hex_05.Def_LeanPool_DeciSigma1_Words_Deletion
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Words
open DeciSigma1.Readers
variable {α S : Type} {k : ℕ}
variable {D : Finset ℕ}
theorem solution : retainedCount D 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
