-- Prove2me | solution 3 for Egrs75.RepairDV.badCount_filter_replicate_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:43:13.635777+00:00
-- url     : https://prove2.me/submissions/e0e06b88-6842-401f-b069-b44dd98cae0b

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold List.replicate; try unfold filter; try unfold bigQ; first | rfl | simp_all | ring | omega | grind | aesop)
