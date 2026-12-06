-- Prove2me | solution 1 for ssc_d1_precision_path
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:41.27602+00:00
-- url     : https://prove2.me/submissions/bff5ec73-ce55-49e7-b8d7-6f663e742960

import Definitions.hex_3a.hex_a0.Def_SscPrecisionPath
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


theorem solution (L initial budget depth : ℕ) (edges : ℕ → ℕ)
    (node : ∀ j, Ssc.D1.Grid (Ssc.D1.packetLogSize L j)) (start : initial≤budget)
    (path : ∀ j<depth, edges j≤budget ∧ 0<Ssc.D1.phaseWidth L j ∧ Ssc.D1.packetLogSize L j≤L) :
    Ssc.D1.pathPrecision L initial edges node depth ≤
      budget*(1+40*depth*(L+1))*2^(Ssc.D1.previousPacketLog L depth) := by
  induction depth with
  | zero => simpa [Ssc.D1.pathPrecision,Ssc.D1.previousPacketLog] using start
  | succ d ih =>
    let a := Ssc.D1.packetLogSize L d
    let u := Ssc.D1.phaseWidth L d
    let m := edges d
    let Q := (2:ℕ)^a
    obtain ⟨mB,up,aL⟩ := path d (by omega)
    change m≤budget at mB
    change 0<u at up
    change a≤L at aL
    have previous := ih (fun j hj => path j (by omega))
    have monotone : Ssc.D1.previousPacketLog L d≤a := by
      dsimp [Ssc.D1.previousPacketLog,a,Ssc.D1.packetLogSize]
      rw [Finset.sum_range_succ]
      exact Nat.mul_le_mul_left 2 (Nat.le_add_right ..)
    have qpos : 1≤Q := Nat.one_le_two_pow
    have past := previous.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) monotone))
    have factor : (3*m+u-1)/u ≤ 3*m := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul up).2
      have b : 3*m≤3*m*u := Nat.le_mul_of_pos_right _ up
      calc
        3*m+u-1 < 3*m+u := Nat.sub_lt (by omega) (by decide)
        _ ≤ 3*m*u+u := Nat.add_le_add_right b u
        _ = _ := (Nat.succ_mul (3*m) u).symm
    have ord : 2^(a-Ssc.D1.gridLevel (node d)) ≤ Q :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    have first : 8*((3*m+u-1)/u)*2^(a-Ssc.D1.gridLevel (node d)) ≤ 24*budget*Q := by
      calc
        _ ≤ 8*(3*budget)*Q := by gcongr; exact factor.trans (Nat.mul_le_mul_left 3 mB)
        _ = _ := by ring
    have second : 8*m*(a+1)≤8*budget*(L+1)*Q := by
      calc
        _ ≤ 8*budget*(L+1) := by gcongr
        _ ≤ _ := Nat.le_mul_of_pos_right _ qpos
    change Ssc.D1.pathPrecision L initial edges node d + 8*((3*m+u-1)/u)*2^(a-Ssc.D1.gridLevel (node d)) +
      8*m*(a+1) ≤ budget*(1+40*(d+1)*(L+1))*Q
    change Ssc.D1.pathPrecision L initial edges node d ≤ budget*(1+40*d*(L+1))*Q at past
    calc
      _ ≤ budget*(1+40*d*(L+1))*Q+24*budget*Q+8*budget*(L+1)*Q := by omega
      _ ≤ _ := by
        have h := Nat.mul_le_mul_left (24*budget*Q) (show 1≤L+1 by omega)
        nlinarith only [h,Nat.zero_le (budget*Q),Nat.zero_le (budget*L*Q)]
