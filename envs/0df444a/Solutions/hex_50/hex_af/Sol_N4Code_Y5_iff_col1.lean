-- Prove2me | solution 1 for N4Code.Y5_iff_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:42:38.922826+00:00
-- url     : https://prove2.me/submissions/320fa032-012f-4657-8896-78e832d16e08

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_f1.hex_f4.Thm_N4Code_Y5_implies_dP_eq_dRow3_add_one
import Theorems.hex_8d.hex_ed.Thm_N4Code_Y5_implies_htrue
import Theorems.hex_78.hex_ec.Thm_N4Code_dOp_eq_min_col1
import Theorems.hex_13.hex_0b.Thm_N4Code_dPp_eq_col1


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1) :
    Y5 C t y ↔ y t = true ∧ min (dRow C 0 y) (dRow C 1 y) ≥ dRow C 3 y + 2 ∧
      dRow C 2 y = dRow C 3 y + 1 := by
  constructor
  · intro hy
    rcases hy with ⟨hpp, hop, hlt⟩
    have hyt : y t = true := Y5_implies_htrue C t y hcol ⟨hpp, hop, hlt⟩
    have hdP : dP C y = dRow C 3 y + 1 :=
      Y5_implies_dP_eq_dRow3_add_one C t y hcol ⟨hpp, hop, hlt⟩
    have hdPp : dPp C t y = dP C y - 1 := (dPp_eq_col1 C t y hcol).1 hyt
    have hdO3 : dO C y = dRow C 3 y := by
      rw [← hpp, hdPp, hdP]
      omega
    have hdOp_min : dOp C t y =
        min (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1)) :=
      dOp_eq_min_col1 C t y hcol hyt
    have hd2 : dRow C 2 y = dRow C 3 y + 1 := by
      unfold dP at hdP
      exact hdP
    have hdO_def : dO C y = min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) := rfl
    have hm : min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) = dRow C 3 y := by
      exact hdO_def.symm.trans hdO3
    have hle0 : dRow C 3 y ≤ dRow C 0 y := by
      have hmm := Nat.min_le_left (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y))
      rw [hm] at hmm
      exact hmm
    have hle1 : dRow C 3 y ≤ dRow C 1 y := by
      have hmm := Nat.min_le_right (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y))
      rw [hm] at hmm
      exact le_trans hmm (Nat.min_le_left _ _)
    have hge0 : dRow C 3 y + 1 ≤ dRow C 0 y - 1 := by
      have hmm := Nat.min_le_left (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1))
      rw [← hdOp_min, hop, hdP] at hmm
      exact hmm
    have hge1 : dRow C 3 y + 1 ≤ dRow C 1 y - 1 := by
      have hmm := Nat.min_le_right (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1))
      rw [← hdOp_min, hop, hdP] at hmm
      exact le_trans hmm (Nat.min_le_left _ _)
    refine ⟨hyt, ?_, hd2⟩
    apply le_min <;> omega
  · intro h
    rcases h with ⟨hyt, hmin, hd2⟩
    have hge0 : dRow C 3 y + 2 ≤ dRow C 0 y := (le_min_iff.mp hmin).1
    have hge1 : dRow C 3 y + 2 ≤ dRow C 1 y := (le_min_iff.mp hmin).2
    have hdO3 : dO C y = dRow C 3 y := by
      rw [show dO C y = min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) by rfl]
      have h30 : dRow C 3 y ≤ dRow C 0 y := by omega
      have h31 : dRow C 3 y ≤ dRow C 1 y := by omega
      rw [Nat.min_eq_right h31, Nat.min_eq_right h30]
    have hdOp : dOp C t y = dRow C 2 y := by
      rw [dOp_eq_min_col1 C t y hcol hyt]
      have hge0' : dRow C 3 y + 1 ≤ dRow C 0 y - 1 := by omega
      have hge1' : dRow C 3 y + 1 ≤ dRow C 1 y - 1 := by omega
      rw [Nat.min_eq_right hge1', Nat.min_eq_right hge0', hd2]
    constructor
    · have hdPp : dPp C t y = dP C y - 1 := (dPp_eq_col1 C t y hcol).1 hyt
      have hdP : dP C y = dRow C 2 y := by
        unfold dP
        rfl
      rw [hdPp, hdP, hd2, hdO3]
      omega
    · constructor
      · rw [hdOp]
        unfold dP
        rfl
      · rw [hdO3, hdOp]
        omega
end N4Code
