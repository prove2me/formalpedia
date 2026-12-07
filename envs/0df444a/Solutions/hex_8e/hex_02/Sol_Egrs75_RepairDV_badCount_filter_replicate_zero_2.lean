-- Prove2me | solution 2 for Egrs75.RepairDV.badCount_filter_replicate_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:59.064389+00:00
-- url     : https://prove2.me/submissions/ab8c2f1c-ace0-49cb-a94b-93e67ac43d65

module
public import Definitions.hex_a1.hex_b7.Def_LeanPool_Egrs75_LeafInduction
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Digits.Lemmas
public import Definitions.hex_7d.hex_90.Def_LeanPool_Egrs75_DigitVector
set_option autoImplicit true
@[expose] public section
public section
open Egrs75 Egrs75.RepairDV
open Nat
open Egrs75
open Egrs75.LeafInduction
theorem solution (q k : ℕ) :
    ((List.replicate k 0).filter (fun d => bigQ q d)).length = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
