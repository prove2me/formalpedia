-- Prove2me | solution 1 for OAI.SingleFold.Counter.System.selected_bound
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:18:12.746131+00:00
-- url     : https://prove2.me/submissions/83355542-617b-498c-bb34-db716e77cbab

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power
import Definitions.hex_ae.hex_40.Def_OAI_NumberTheory_SingleFold_Binary
import Definitions.hex_6a.hex_8d.Def_OAI_NumberTheory_SingleFold_Packed
import Definitions.hex_2e.hex_3d.Def_OAI_NumberTheory_SingleFold_CounterMachine

open OAI OAI.SingleFold OAI.SingleFold.Counter OAI.SingleFold.Counter.System
open Packed
variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq Q] [DecidableEq J]
variable {M : Machine Q J} {d : J → ℕ} {v : Witness Q J}
variable (h : System M d v)
include h


theorem solution (P : Q → Bool → Prop) [DecidableRel P] : selected (M:=M) (v:=v) P < v.B^v.k := by
  have harc : ∀ q, (∑ b : Bool, if P q b then arc M v q b else 0) ≤ v.state q := by
    intro q
    have hb := h.branch q
    have le1 : (∑ b : Bool, if P q b then arc M v q b else 0) ≤ ∑ b : Bool, arc M v q b :=
      Finset.sum_le_sum (fun b _ => by split <;> omega)
    refine le_trans le1 ?_
    simp only [Fintype.sum_bool]
    unfold arc
    revert hb
    cases M.instr q <;> intro hb <;> simp only at hb ⊢ <;> omega
  have h1 : selected (M:=M) (v:=v) P ≤ v.mask := by
    unfold selected; rw [← h.partition]
    exact Finset.sum_le_sum (fun q _ => harc q)
  have hB : 2 ≤ v.B := by have := h.bound; unfold baseC at this; omega
  have hm := h.mask
  have hH := h.full
  have hpos : 0 < v.B ^ v.k := by positivity
  have : v.mask ≤ (v.B - 1) * v.mask := Nat.le_mul_of_pos_left _ (by omega)
  omega

