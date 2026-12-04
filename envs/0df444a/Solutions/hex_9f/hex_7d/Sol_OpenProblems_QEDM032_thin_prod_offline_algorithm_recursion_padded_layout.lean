-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded_layout
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-03T20:55:37.646675+00:00
-- url     : https://prove2.me/submissions/0110acae-a61b-4de2-b7b5-913d373af140

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded

namespace OpenProblems.QEDM032
noncomputable section

set_option maxHeartbeats 4000000

def layoutProg : List WRInstr :=
  [ .const 14 1, .const 15 2, .const 16 3, .const 17 0,
    .load 1 17, .const 17 1, .load 2 17, .const 17 2, .load 3 17,
    .mul 4 1 2, .mul 17 15 4, .mul 18 15 3, .add 17 17 18,
    .add 5 17 16, .add 6 16 4,
    .const 7 0, .const 8 0, .add 8 8 4,
    .jlt 7 8 20, .jmp 26,
    .add 9 6 7, .load 10 9, .add 9 5 7, .store 9 10, .add 7 7 14, .jmp 18,
    .const 7 0,
    .jlt 7 8 29, .jmp 40,
    .div 11 7 2, .mul 12 11 2, .sub 12 7 12, .mul 13 12 1, .add 13 13 11,
    .add 9 5 13, .load 10 9, .add 9 6 7, .store 9 10, .add 7 7 14, .jmp 27,
    .const 19 0 ]

@[simp] lemma lay_0 : layoutProg[0]? = some (.const 14 1) := by simp [layoutProg]
@[simp] lemma lay_1 : layoutProg[1]? = some (.const 15 2) := by simp [layoutProg]
@[simp] lemma lay_2 : layoutProg[2]? = some (.const 16 3) := by simp [layoutProg]
@[simp] lemma lay_3 : layoutProg[3]? = some (.const 17 0) := by simp [layoutProg]
@[simp] lemma lay_4 : layoutProg[4]? = some (.load 1 17) := by simp [layoutProg]
@[simp] lemma lay_5 : layoutProg[5]? = some (.const 17 1) := by simp [layoutProg]
@[simp] lemma lay_6 : layoutProg[6]? = some (.load 2 17) := by simp [layoutProg]
@[simp] lemma lay_7 : layoutProg[7]? = some (.const 17 2) := by simp [layoutProg]
@[simp] lemma lay_8 : layoutProg[8]? = some (.load 3 17) := by simp [layoutProg]
@[simp] lemma lay_9 : layoutProg[9]? = some (.mul 4 1 2) := by simp [layoutProg]
@[simp] lemma lay_10 : layoutProg[10]? = some (.mul 17 15 4) := by simp [layoutProg]
@[simp] lemma lay_11 : layoutProg[11]? = some (.mul 18 15 3) := by simp [layoutProg]
@[simp] lemma lay_12 : layoutProg[12]? = some (.add 17 17 18) := by simp [layoutProg]
@[simp] lemma lay_13 : layoutProg[13]? = some (.add 5 17 16) := by simp [layoutProg]
@[simp] lemma lay_14 : layoutProg[14]? = some (.add 6 16 4) := by simp [layoutProg]
@[simp] lemma lay_15 : layoutProg[15]? = some (.const 7 0) := by simp [layoutProg]
@[simp] lemma lay_16 : layoutProg[16]? = some (.const 8 0) := by simp [layoutProg]
@[simp] lemma lay_17 : layoutProg[17]? = some (.add 8 8 4) := by simp [layoutProg]
@[simp] lemma lay_18 : layoutProg[18]? = some (.jlt 7 8 20) := by simp [layoutProg]
@[simp] lemma lay_19 : layoutProg[19]? = some (.jmp 26) := by simp [layoutProg]
@[simp] lemma lay_20 : layoutProg[20]? = some (.add 9 6 7) := by simp [layoutProg]
@[simp] lemma lay_21 : layoutProg[21]? = some (.load 10 9) := by simp [layoutProg]
@[simp] lemma lay_22 : layoutProg[22]? = some (.add 9 5 7) := by simp [layoutProg]
@[simp] lemma lay_23 : layoutProg[23]? = some (.store 9 10) := by simp [layoutProg]
@[simp] lemma lay_24 : layoutProg[24]? = some (.add 7 7 14) := by simp [layoutProg]
@[simp] lemma lay_25 : layoutProg[25]? = some (.jmp 18) := by simp [layoutProg]
@[simp] lemma lay_26 : layoutProg[26]? = some (.const 7 0) := by simp [layoutProg]
@[simp] lemma lay_27 : layoutProg[27]? = some (.jlt 7 8 29) := by simp [layoutProg]
@[simp] lemma lay_28 : layoutProg[28]? = some (.jmp 40) := by simp [layoutProg]
@[simp] lemma lay_29 : layoutProg[29]? = some (.div 11 7 2) := by simp [layoutProg]
@[simp] lemma lay_30 : layoutProg[30]? = some (.mul 12 11 2) := by simp [layoutProg]
@[simp] lemma lay_31 : layoutProg[31]? = some (.sub 12 7 12) := by simp [layoutProg]
@[simp] lemma lay_32 : layoutProg[32]? = some (.mul 13 12 1) := by simp [layoutProg]
@[simp] lemma lay_33 : layoutProg[33]? = some (.add 13 13 11) := by simp [layoutProg]
@[simp] lemma lay_34 : layoutProg[34]? = some (.add 9 5 13) := by simp [layoutProg]
@[simp] lemma lay_35 : layoutProg[35]? = some (.load 10 9) := by simp [layoutProg]
@[simp] lemma lay_36 : layoutProg[36]? = some (.add 9 6 7) := by simp [layoutProg]
@[simp] lemma lay_37 : layoutProg[37]? = some (.store 9 10) := by simp [layoutProg]
@[simp] lemma lay_38 : layoutProg[38]? = some (.add 7 7 14) := by simp [layoutProg]
@[simp] lemma lay_39 : layoutProg[39]? = some (.jmp 27) := by simp [layoutProg]
@[simp] lemma lay_40 : layoutProg[40]? = some (.const 19 0) := by simp [layoutProg]

lemma layoutProg_length : layoutProg.length = 41 := by simp [layoutProg]

/-! ## Single-instruction step lemmas -/

lemma step_const {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d v : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.const d v)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (v % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_load {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.load d a)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (s.mem (s.reg a) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_store {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc a r : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.store a r)) :
    wrStep prog w tape s = { s with pc := pc + 1, mem := Function.update s.mem (s.reg a) (s.reg r) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_add {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.add d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a + s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_sub {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.sub d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a - s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_mul {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.mul d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a * s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_div {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.div d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (s.reg a / s.reg b % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_jmp {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc t : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.jmp t)) :
    wrStep prog w tape s = { s with pc := t } := by
  rw [← hpc] at h
  simp only [wrStep, h]

lemma step_jlt {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc a b t : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.jlt a b t)) :
    wrStep prog w tape s = { s with pc := if s.reg a < s.reg b then t else pc + 1 } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]
  by_cases hlt : s.reg a < s.reg b <;> simp [hlt]

structure SetupInv (s : WRCfg) (N D p : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 18
  r0 : c.reg 0 = s.reg 0
  r1 : c.reg 1 = N
  r2 : c.reg 2 = D
  r4 : c.reg 4 = N * D
  r5 : c.reg 5 = 3 + 2 * (N * D) + 2 * p
  r6 : c.reg 6 = 3 + N * D
  r7 : c.reg 7 = 0
  r8 : c.reg 8 = N * D
  r14 : c.reg 14 = 1
  mem : c.mem = s.mem

lemma setup_run (w N D p : ℕ) (s : WRCfg)
    (hs : s.pc = 0) (hm0 : s.mem 0 = N) (hm1 : s.mem 1 = D) (hm2 : s.mem 2 = p)
    (hNw : N < 2 ^ w) (hDw : D < 2 ^ w) (hpw : p < 2 ^ w)
    (hSw : 3 + 2 * (N * D) + 2 * p < 2 ^ w) :
    ∃ c, (wrStep layoutProg w (fun _ => 0))^[18] s = c ∧ SetupInv s N D p c := by
  have hpow1 : 1 < 2 ^ w := by omega
  have hpow2 : 2 < 2 ^ w := by omega
  have hpow3 : 3 < 2 ^ w := by omega
  have hNDw : N * D < 2 ^ w := by omega
  have h2NDw : 2 * (N * D) < 2 ^ w := by omega
  have h2pw : 2 * p < 2 ^ w := by omega
  have h2ND2pw : 2 * (N * D) + 2 * p < 2 ^ w := by omega
  have h3NDw : 3 + N * D < 2 ^ w := by omega
  have hSw' : 2 * (N * D) + 2 * p + 3 < 2 ^ w := by omega
  let e1 : WRCfg := { s with pc := 1, reg := Function.update s.reg 14 (1 % 2 ^ w) }
  have q1 : wrStep layoutProg w (fun _ => 0) s = e1 := step_const (s := s) (pc := 0) hs lay_0
  let e2 : WRCfg := { e1 with pc := 2, reg := Function.update e1.reg 15 (2 % 2 ^ w) }
  have q2 : wrStep layoutProg w (fun _ => 0) e1 = e2 := step_const (s := e1) (pc := 1) rfl lay_1
  let e3 : WRCfg := { e2 with pc := 3, reg := Function.update e2.reg 16 (3 % 2 ^ w) }
  have q3 : wrStep layoutProg w (fun _ => 0) e2 = e3 := step_const (s := e2) (pc := 2) rfl lay_2
  let e4 : WRCfg := { e3 with pc := 4, reg := Function.update e3.reg 17 (0 % 2 ^ w) }
  have q4 : wrStep layoutProg w (fun _ => 0) e3 = e4 := step_const (s := e3) (pc := 3) rfl lay_3
  let e5 : WRCfg := { e4 with pc := 5, reg := Function.update e4.reg 1 (e4.mem (e4.reg 17) % 2 ^ w) }
  have q5 : wrStep layoutProg w (fun _ => 0) e4 = e5 := step_load (s := e4) (pc := 4) rfl lay_4
  let e6 : WRCfg := { e5 with pc := 6, reg := Function.update e5.reg 17 (1 % 2 ^ w) }
  have q6 : wrStep layoutProg w (fun _ => 0) e5 = e6 := step_const (s := e5) (pc := 5) rfl lay_5
  let e7 : WRCfg := { e6 with pc := 7, reg := Function.update e6.reg 2 (e6.mem (e6.reg 17) % 2 ^ w) }
  have q7 : wrStep layoutProg w (fun _ => 0) e6 = e7 := step_load (s := e6) (pc := 6) rfl lay_6
  let e8 : WRCfg := { e7 with pc := 8, reg := Function.update e7.reg 17 (2 % 2 ^ w) }
  have q8 : wrStep layoutProg w (fun _ => 0) e7 = e8 := step_const (s := e7) (pc := 7) rfl lay_7
  let e9 : WRCfg := { e8 with pc := 9, reg := Function.update e8.reg 3 (e8.mem (e8.reg 17) % 2 ^ w) }
  have q9 : wrStep layoutProg w (fun _ => 0) e8 = e9 := step_load (s := e8) (pc := 8) rfl lay_8
  let e10 : WRCfg := { e9 with pc := 10, reg := Function.update e9.reg 4 (e9.reg 1 * e9.reg 2 % 2 ^ w) }
  have q10 : wrStep layoutProg w (fun _ => 0) e9 = e10 := step_mul (s := e9) (pc := 9) rfl lay_9
  let e11 : WRCfg := { e10 with pc := 11, reg := Function.update e10.reg 17 (e10.reg 15 * e10.reg 4 % 2 ^ w) }
  have q11 : wrStep layoutProg w (fun _ => 0) e10 = e11 := step_mul (s := e10) (pc := 10) rfl lay_10
  let e12 : WRCfg := { e11 with pc := 12, reg := Function.update e11.reg 18 (e11.reg 15 * e11.reg 3 % 2 ^ w) }
  have q12 : wrStep layoutProg w (fun _ => 0) e11 = e12 := step_mul (s := e11) (pc := 11) rfl lay_11
  let e13 : WRCfg := { e12 with pc := 13, reg := Function.update e12.reg 17 ((e12.reg 17 + e12.reg 18) % 2 ^ w) }
  have q13 : wrStep layoutProg w (fun _ => 0) e12 = e13 := step_add (s := e12) (pc := 12) rfl lay_12
  let e14 : WRCfg := { e13 with pc := 14, reg := Function.update e13.reg 5 ((e13.reg 17 + e13.reg 16) % 2 ^ w) }
  have q14 : wrStep layoutProg w (fun _ => 0) e13 = e14 := step_add (s := e13) (pc := 13) rfl lay_13
  let e15 : WRCfg := { e14 with pc := 15, reg := Function.update e14.reg 6 ((e14.reg 16 + e14.reg 4) % 2 ^ w) }
  have q15 : wrStep layoutProg w (fun _ => 0) e14 = e15 := step_add (s := e14) (pc := 14) rfl lay_14
  let e16 : WRCfg := { e15 with pc := 16, reg := Function.update e15.reg 7 (0 % 2 ^ w) }
  have q16 : wrStep layoutProg w (fun _ => 0) e15 = e16 := step_const (s := e15) (pc := 15) rfl lay_15
  let e17 : WRCfg := { e16 with pc := 17, reg := Function.update e16.reg 8 (0 % 2 ^ w) }
  have q17 : wrStep layoutProg w (fun _ => 0) e16 = e17 := step_const (s := e16) (pc := 16) rfl lay_16
  let e18 : WRCfg := { e17 with pc := 18, reg := Function.update e17.reg 8 ((e17.reg 8 + e17.reg 4) % 2 ^ w) }
  have q18 : wrStep layoutProg w (fun _ => 0) e17 = e18 := step_add (s := e17) (pc := 17) rfl lay_17
  refine ⟨e18, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2,
      Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4,
      Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6,
      Function.iterate_succ_apply, q7, Function.iterate_succ_apply, q8,
      Function.iterate_succ_apply, q9, Function.iterate_succ_apply, q10,
      Function.iterate_succ_apply, q11, Function.iterate_succ_apply, q12,
      Function.iterate_succ_apply, q13, Function.iterate_succ_apply, q14,
      Function.iterate_succ_apply, q15, Function.iterate_succ_apply, q16,
      Function.iterate_succ_apply, q17, Function.iterate_succ_apply, q18]
    rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp [e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1,
        Function.update_apply, hm0, hm1, hm2,
        Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
        Nat.mod_eq_of_lt hNw, Nat.mod_eq_of_lt hDw, Nat.mod_eq_of_lt hpw,
        Nat.mod_eq_of_lt hNDw, Nat.mod_eq_of_lt h2NDw, Nat.mod_eq_of_lt h2pw,
        Nat.mod_eq_of_lt h2ND2pw, Nat.mod_eq_of_lt h3NDw, Nat.mod_eq_of_lt hSw,
        Nat.mod_eq_of_lt hSw']
    all_goals omega


lemma wrStep_pc_eq_succ_of_not_jump {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ}
    {s : WRCfg} {ins : WRInstr}
    (h : prog[s.pc]? = some ins) (hnj : wrJumpTarget ins = none) (hnh : ins ≠ .halt) :
    (wrStep prog w tape s).pc = s.pc + 1 := by
  cases ins <;> simp_all [wrStep, wrJumpTarget]

lemma setup_ins_safe (i : ℕ) (hi : i < 18) (ins : WRInstr)
    (h : layoutProg[i]? = some ins) : wrJumpTarget ins = none ∧ ins ≠ .halt := by
  interval_cases i <;>
    (simp only [lay_0, lay_1, lay_2, lay_3, lay_4, lay_5, lay_6, lay_7, lay_8, lay_9,
      lay_10, lay_11, lay_12, lay_13, lay_14, lay_15, lay_16, lay_17] at h
     injection h with h
     subst h
     simp [wrJumpTarget])

lemma setup_pc_le (w N D p : ℕ) (s : WRCfg) (hs : s.pc = 0) :
    ∀ j ≤ 18, ((wrStep layoutProg w (fun _ => 0))^[j] s).pc ≤ j := by
  intro j hj
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hpc := ih (by omega)
    have hlt : ((wrStep layoutProg w (fun _ => 0))^[j] s).pc < layoutProg.length := by
      rw [layoutProg_length]; omega
    obtain ⟨ins, hins⟩ : ∃ ins, layoutProg[((wrStep layoutProg w (fun _ => 0))^[j] s).pc]? = some ins := by
      cases h : layoutProg[((wrStep layoutProg w (fun _ => 0))^[j] s).pc]? with
      | none =>
          exfalso
          have := List.getElem?_eq_none_iff.mp h
          omega
      | some ins => exact ⟨ins, rfl⟩
    obtain ⟨hnj, hnh⟩ := setup_ins_safe _ (by omega) ins hins
    rw [wrStep_pc_eq_succ_of_not_jump hins hnj hnh]
    omega

def rowMajorYBlock {ε : ℝ} {K : ℕ} (x : PadInst ε K) : List ℕ :=
  (List.range (x.N * x.D)).map (fun t => wrInt (x.Y (t / x.N) (t % x.N)))

lemma rowMajorYBlock_length {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    (rowMajorYBlock x).length = x.N * x.D := by
  simp [rowMajorYBlock]

lemma padInst_enc_eq {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    x.enc = [x.N, x.D, x.pairs.length] ++ rowMajorX x ++ rowMajorYBlock x ++ wrPairs x.pairs := by
  simp [PadInst.enc, rowMajorX, rowMajorYBlock, Nat.mul_comm]

lemma bandedEnc_eq {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    bandedEnc x = [x.N, x.D, x.pairs.length] ++ rowMajorX x ++ colMajorY x ++ wrPairs x.pairs := rfl

/-- The `getD` of a four-fold append at an arbitrary index. -/
lemma getD_append4 (a b c d : List ℕ) (n : ℕ) :
    (a ++ b ++ c ++ d).getD n 0 =
      if n < a.length then a.getD n 0
      else if n < a.length + b.length then b.getD (n - a.length) 0
      else if n < a.length + b.length + c.length then
        c.getD (n - a.length - b.length) 0
      else d.getD (n - a.length - b.length - c.length) 0 := by
  simp only [List.append_assoc]
  by_cases h1 : n < a.length
  · rw [List.getD_append _ _ _ _ h1]
    simp [h1]
  · have h1' : a.length ≤ n := by omega
    rw [List.getD_append_right _ _ _ _ h1']
    rw [if_neg h1]
    by_cases h2 : n - a.length < b.length
    · rw [List.getD_append _ _ _ _ h2]
      have h2' : n < a.length + b.length := by omega
      simp [h2']
    · have h2' : ¬ n < a.length + b.length := by omega
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [if_neg h2']
      by_cases h3 : n - a.length - b.length < c.length
      · rw [List.getD_append _ _ _ _ h3]
        have h3' : n < a.length + b.length + c.length := by omega
        simp [h3']
      · have h3' : ¬ n < a.length + b.length + c.length := by omega
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [if_neg h3']

/-- The transpose source index is inside the `Y` block. -/
lemma transpose_src_lt {ε : ℝ} {K : ℕ} (x : PadInst ε K) (k : ℕ)
    (hk : k < x.N * x.D) :
    (k % x.D) * x.N + k / x.D < x.N * x.D := by
  have hDpos : 0 < x.D := x.hD.1
  have hNpos : 0 < x.N := by
    by_contra h
    have hN0 : x.N = 0 := Nat.eq_zero_of_not_pos h
    rw [hN0, Nat.zero_mul] at hk
    omega
  have hdiv : k / x.D < x.N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)
  have hmod : k % x.D < x.D := Nat.mod_lt _ hDpos
  have hq_lt : k / x.D < (x.D - k % x.D) * x.N := by
    have h1 : k / x.D + 1 ≤ x.N := by omega
    have h2 : x.N ≤ (x.D - k % x.D) * x.N := by
      calc x.N = 1 * x.N := (one_mul _).symm
        _ ≤ (x.D - k % x.D) * x.N := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum : (k % x.D) * x.N + k / x.D <
      (k % x.D) * x.N + (x.D - k % x.D) * x.N := Nat.add_lt_add_left hq_lt _
  have heq : (k % x.D) * x.N + (x.D - k % x.D) * x.N = x.D * x.N := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [heq] at hsum
  rwa [Nat.mul_comm x.D x.N] at hsum

/-- Row-major and column-major `Y` blocks agree after the transpose index map. -/
lemma rowMajorYBlock_getD_transpose {ε : ℝ} {K : ℕ} (x : PadInst ε K) (k : ℕ)
    (hk : k < x.N * x.D) :
    (rowMajorYBlock x).getD ((k % x.D) * x.N + k / x.D) 0 =
      (colMajorY x).getD k 0 := by
  have hDpos : 0 < x.D := x.hD.1
  have hNpos : 0 < x.N := by
    by_contra h
    have hN0 : x.N = 0 := Nat.eq_zero_of_not_pos h
    rw [hN0, Nat.zero_mul] at hk
    omega
  have hdiv : k / x.D < x.N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)
  have hmod : k % x.D < x.D := Nat.mod_lt _ hDpos
  have hsrc : (k % x.D) * x.N + k / x.D < x.N * x.D := by
    have hq_lt : k / x.D < (x.D - k % x.D) * x.N := by
      have h1 : k / x.D + 1 ≤ x.N := by omega
      have h2 : x.N ≤ (x.D - k % x.D) * x.N := by
        calc x.N = 1 * x.N := (one_mul _).symm
          _ ≤ (x.D - k % x.D) * x.N := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsum : (k % x.D) * x.N + k / x.D <
        (k % x.D) * x.N + (x.D - k % x.D) * x.N := Nat.add_lt_add_left hq_lt _
    have heq : (k % x.D) * x.N + (x.D - k % x.D) * x.N = x.D * x.N := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [heq] at hsum
    rwa [Nat.mul_comm x.D x.N] at hsum
  have hdiv' : ((k % x.D) * x.N + k / x.D) / x.N = k % x.D := by
    rw [show (k % x.D) * x.N + k / x.D = k / x.D + x.N * (k % x.D) by ring]
    rw [Nat.add_mul_div_left _ _ hNpos]
    rw [Nat.div_eq_of_lt hdiv]
    omega
  have hmod' : ((k % x.D) * x.N + k / x.D) % x.N = k / x.D := by
    rw [show (k % x.D) * x.N + k / x.D = k / x.D + x.N * (k % x.D) by ring]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hdiv
  simp only [rowMajorYBlock, colMajorY, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range hsrc, Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
  rw [hdiv', hmod']

lemma pad_enc_length' {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    x.enc.length = 3 + 2 * (x.N * x.D) + 2 * x.pairs.length := by
  rw [padInst_enc_eq]
  simp [rowMajorX_length, rowMajorYBlock_length, wrPairs_length]
  omega

lemma bandedEnc_length' {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    (bandedEnc x).length = 3 + 2 * (x.N * x.D) + 2 * x.pairs.length := by
  rw [bandedEnc_eq]
  simp [rowMajorX_length, colMajorY_length, wrPairs_length]
  omega

/-- The common prefix (header and `X` block) is the same in both encodings. -/
lemma enc_getD_lt_Yb {ε : ℝ} {K : ℕ} (x : PadInst ε K) {a : ℕ}
    (ha : a < 3 + x.N * x.D) :
    x.enc.getD a 0 = (bandedEnc x).getD a 0 := by
  rw [padInst_enc_eq, bandedEnc_eq, getD_append4, getD_append4]
  simp only [rowMajorX_length, rowMajorYBlock_length, colMajorY_length]
  by_cases h3 : a < 3
  · simp [h3]
  · have h3' : ¬ a < 3 := h3
    simp [h3', ha]

/-- The pair-list suffix is the same in both encodings. -/
lemma enc_getD_ge_Yb_add {ε : ℝ} {K : ℕ} (x : PadInst ε K) {a : ℕ}
    (ha : 3 + x.N * x.D + x.N * x.D ≤ a)
    (haL : a < x.enc.length) :
    x.enc.getD a 0 = (bandedEnc x).getD a 0 := by
  rw [padInst_enc_eq, bandedEnc_eq, getD_append4, getD_append4]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, rowMajorX_length, rowMajorYBlock_length,
    colMajorY_length, wrPairs_length]
  have hlen : x.enc.length = 3 + x.N * x.D + x.N * x.D + 2 * x.pairs.length := by
    rw [pad_enc_length']; omega
  have hlenb : (bandedEnc x).length = 3 + x.N * x.D + x.N * x.D + 2 * x.pairs.length := by
    rw [bandedEnc_length']; omega
  have ha' : ¬ a < 3 := by omega
  have haX : ¬ a < 3 + x.N * x.D := by omega
  have haY : ¬ a < 3 + x.N * x.D + x.N * x.D := by omega
  have haP : a < 3 + x.N * x.D + x.N * x.D + 2 * x.pairs.length := by omega
  simp [ha', haX, haY]

/-- The `Y` block of the banded layout is the column-major encoding. -/
lemma bandedEnc_getD_Y {ε : ℝ} {K : ℕ} (x : PadInst ε K) {a : ℕ}
    (ha : 3 + x.N * x.D ≤ a) (haL : a < 3 + x.N * x.D + x.N * x.D) :
    (bandedEnc x).getD a 0 = (colMajorY x).getD (a - (3 + x.N * x.D)) 0 := by
  rw [bandedEnc_eq, getD_append4]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, rowMajorX_length, colMajorY_length,
    wrPairs_length]
  have ha' : ¬ a < 3 := by omega
  have haX : ¬ a < 3 + x.N * x.D := by omega
  have haY : a < 3 + x.N * x.D + x.N * x.D := haL
  simp [ha', haX, haY]
  congr 1
  rw [Nat.sub_sub]

/-- The `Y` block of the input is the row-major block. -/
lemma enc_getD_Y {ε : ℝ} {K : ℕ} (x : PadInst ε K) {a : ℕ}
    (ha : 3 + x.N * x.D ≤ a) (haL : a < 3 + x.N * x.D + x.N * x.D) :
    x.enc.getD a 0 = (rowMajorYBlock x).getD (a - (3 + x.N * x.D)) 0 := by
  rw [padInst_enc_eq, getD_append4]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, rowMajorX_length, rowMajorYBlock_length,
    wrPairs_length]
  have ha' : ¬ a < 3 := by omega
  have haX : ¬ a < 3 + x.N * x.D := by omega
  have haY : a < 3 + x.N * x.D + x.N * x.D := haL
  simp [ha', haX, haY]
  congr 1
  rw [Nat.sub_sub]

def MemBlock (m0 : ℕ → ℕ) (Y : List ℕ) (base k : ℕ) : ℕ → ℕ :=
  fun a => if a < base then m0 a
    else if a < base + k then Y.getD (a - base) 0
    else m0 a

lemma MemBlock_zero (m0 : ℕ → ℕ) (Y : List ℕ) (base : ℕ) :
    MemBlock m0 Y base 0 = m0 := by
  funext a
  by_cases h : a < base
  · simp [MemBlock, h]
  · simp [MemBlock, h]

lemma memBlock_update (m0 : ℕ → ℕ) (Y : List ℕ) (base k : ℕ) (hk : k < Y.length) :
    Function.update (MemBlock m0 Y base k) (base + k) (Y.getD k 0) =
      MemBlock m0 Y base (k + 1) := by
  funext a
  by_cases ha : a = base + k
  · subst ha
    rw [Function.update_self]
    have h1 : ¬ base + k < base := by omega
    have h2 : base + k < base + (k + 1) := by omega
    simp [MemBlock, h1, h2]
  · rw [Function.update_of_ne ha]
    by_cases h1 : a < base
    · simp [MemBlock, h1]
    · by_cases h2 : a < base + k
      · have h2' : a < base + (k + 1) := by omega
        simp [MemBlock, h1, h2, h2']
      · have hlt : base + k < a := by omega
        have h2' : ¬ a < base + (k + 1) := by omega
        simp [MemBlock, h1, h2, h2']

lemma iterate_trans {α : Type} {f : α → α} {a b c : α} {m n : ℕ}
    (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[m + n] a = c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

/-- Invariant of the copy loop that fills the scratch block with the `Y` block. -/
structure AInv (s0 : WRCfg) (Y : List ℕ) (N D S Yb lim k : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 18
  r0 : c.reg 0 = s0.reg 0
  r1 : c.reg 1 = N
  r2 : c.reg 2 = D
  r5 : c.reg 5 = S
  r6 : c.reg 6 = Yb
  r7 : c.reg 7 = k
  r8 : c.reg 8 = lim
  r14 : c.reg 14 = 1
  mem : c.mem = MemBlock s0.mem Y S k

/-- State at the start of the transpose loop. -/
structure BStart (s0 : WRCfg) (Y : List ℕ) (N D S Yb lim : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 27
  r0 : c.reg 0 = s0.reg 0
  r1 : c.reg 1 = N
  r2 : c.reg 2 = D
  r5 : c.reg 5 = S
  r6 : c.reg 6 = Yb
  r7 : c.reg 7 = 0
  r8 : c.reg 8 = lim
  r14 : c.reg 14 = 1
  mem : c.mem = MemBlock s0.mem Y S lim

/-- One iteration of the copy loop. -/
lemma phaseA_step {w : ℕ} (s0 : WRCfg) (Y : List ℕ) (N D S Yb lim k : ℕ) (c : WRCfg)
    (h : AInv s0 Y N D S Yb lim k c) (hk : k < lim)
    (hYlen : Y.length = lim)
    (hYbS : Yb + lim ≤ S)
    (hSw : S + lim < 2 ^ w)
    (hYw : ∀ z ∈ Y, z < 2 ^ w)
    (hs0 : ∀ i < lim, s0.mem (Yb + i) = Y.getD i 0) :
    ∃ c', (wrStep layoutProg w (fun _ => 0))^[7] c = c' ∧
      AInv s0 Y N D S Yb lim (k + 1) c' ∧
      (∀ j < 7, ((wrStep layoutProg w (fun _ => 0))^[j] c).pc < layoutProg.length) := by
  have hYbkw : Yb + k < 2 ^ w := by omega
  have hSkw : S + k < 2 ^ w := by omega
  have hk1w : k + 1 < 2 ^ w := by omega
  have hYval : Y.getD k 0 < 2 ^ w := by
    have hkY : k < Y.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkY]
    exact hYw _ (List.getElem_mem hkY)
  have hYval' : Y[k]?.getD 0 < 2 ^ w := by
    simpa [List.getD_eq_getElem?_getD] using hYval
  have hmemY : c.mem (Yb + k) = Y.getD k 0 := by
    rw [h.mem]
    have hlt : Yb + k < S := by omega
    simp [MemBlock, hlt]
    exact hs0 k hk
  -- test (takes the jump because k < lim)
  let c1 : WRCfg := { c with pc := 20 }
  have q1 : wrStep layoutProg w (fun _ => 0) c = c1 := by
    rw [step_jlt (s := c) (pc := 18) h.pc lay_18]
    have hlt : c.reg 7 < c.reg 8 := by rw [h.r7, h.r8]; exact hk
    simp [c1, hlt]
  let c2 : WRCfg := { c1 with pc := 21, reg := Function.update c1.reg 9 ((c1.reg 6 + c1.reg 7) % 2 ^ w) }
  have q2 : wrStep layoutProg w (fun _ => 0) c1 = c2 := step_add (s := c1) (pc := 20) rfl lay_20
  have hc2_9 : c2.reg 9 = Yb + k := by
    simp [c2, c1, h.r6, h.r7, Nat.mod_eq_of_lt hYbkw]
  let c3 : WRCfg := { c2 with pc := 22, reg := Function.update c2.reg 10 (c2.mem (c2.reg 9) % 2 ^ w) }
  have q3 : wrStep layoutProg w (fun _ => 0) c2 = c3 := step_load (s := c2) (pc := 21) rfl lay_21
  have hc3_10 : c3.reg 10 = Y.getD k 0 := by
    simp [c3, c2, c1, hc2_9, h.r6, h.r7, hmemY, Nat.mod_eq_of_lt hYbkw,
      List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt hYval']
  let c4 : WRCfg := { c3 with pc := 23, reg := Function.update c3.reg 9 ((c3.reg 5 + c3.reg 7) % 2 ^ w) }
  have q4 : wrStep layoutProg w (fun _ => 0) c3 = c4 := step_add (s := c3) (pc := 22) rfl lay_22
  have hc4_9 : c4.reg 9 = S + k := by
    simp [c4, c3, c2, c1, h.r5, h.r7, Nat.mod_eq_of_lt hSkw]
  let c5 : WRCfg := { c4 with pc := 24, mem := Function.update c4.mem (c4.reg 9) (c4.reg 10) }
  have q5 : wrStep layoutProg w (fun _ => 0) c4 = c5 := step_store (s := c4) (pc := 23) rfl lay_23
  let c6 : WRCfg := { c5 with pc := 25, reg := Function.update c5.reg 7 ((c5.reg 7 + c5.reg 14) % 2 ^ w) }
  have q6 : wrStep layoutProg w (fun _ => 0) c5 = c6 := step_add (s := c5) (pc := 24) rfl lay_24
  have hc6_7 : c6.reg 7 = k + 1 := by
    simp [c6, c5, c4, c3, c2, c1, h.r7, h.r14, Nat.mod_eq_of_lt hk1w]
  let c7 : WRCfg := { c6 with pc := 18 }
  have q7 : wrStep layoutProg w (fun _ => 0) c6 = c7 := step_jmp (s := c6) (pc := 25) rfl lay_25
  have hrun : (wrStep layoutProg w (fun _ => 0))^[7] c = c7 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2,
      Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4,
      Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6,
      Function.iterate_succ_apply, q7]
    rfl
  have hmem : c7.mem = MemBlock s0.mem Y S (k + 1) := by
    have hc5_mem : c5.mem = Function.update (MemBlock s0.mem Y S k) (S + k) (Y.getD k 0) := by
      rw [show c5.mem = Function.update c4.mem (c4.reg 9) (c4.reg 10) from rfl, hc4_9]
      have hc4_10 : c4.reg 10 = Y.getD k 0 := by
        simp [c4, hc3_10]
      rw [hc4_10]
      congr 1
      simpa using h.mem
    rw [show c7.mem = c5.mem from rfl, hc5_mem]
    exact memBlock_update s0.mem Y S k (by rw [hYlen]; exact hk)
  refine ⟨c7, hrun, ?_, ?_⟩
  · refine AInv.mk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmem
    all_goals simp [c7, c6, c5, c4, c3, c2, c1, h.r0, h.r1, h.r2, h.r5, h.r6, h.r7, h.r8,
      h.r14, hc6_7, Nat.mod_eq_of_lt hk1w]
  · have e1 : (wrStep layoutProg w (fun _ => 0))^[1] c = c1 := by simpa using q1
    have e2 : (wrStep layoutProg w (fun _ => 0))^[1] c1 = c2 := by simpa using q2
    have e3 : (wrStep layoutProg w (fun _ => 0))^[1] c2 = c3 := by simpa using q3
    have e4 : (wrStep layoutProg w (fun _ => 0))^[1] c3 = c4 := by simpa using q4
    have e5 : (wrStep layoutProg w (fun _ => 0))^[1] c4 = c5 := by simpa using q5
    have e6 : (wrStep layoutProg w (fun _ => 0))^[1] c5 = c6 := by simpa using q6
    have e7 : (wrStep layoutProg w (fun _ => 0))^[1] c6 = c7 := by simpa using q7
    have e12 := iterate_trans e1 e2
    have e123 := iterate_trans e12 e3
    have e1234 := iterate_trans e123 e4
    have e12345 := iterate_trans e1234 e5
    have e123456 := iterate_trans e12345 e6
    have e1234567 := iterate_trans e123456 e7
    intro j hj
    interval_cases j
    · simp [h.pc, layoutProg_length]
    · rw [e1]; simp [c1, layoutProg_length]
    · rw [e12]; simp [c2, layoutProg_length]
    · rw [e123]; simp [c3, layoutProg_length]
    · rw [e1234]; simp [c4, layoutProg_length]
    · rw [e12345]; simp [c5, layoutProg_length]
    · rw [e123456]; simp [c6, layoutProg_length]

/-- The last test of the copy loop, the jump to the transpose setup, and the counter reset. -/
lemma phaseA_finish {w : ℕ} (s0 : WRCfg) (Y : List ℕ) (N D S Yb lim : ℕ) (c : WRCfg)
    (h : AInv s0 Y N D S Yb lim lim c) :
    ∃ c', (wrStep layoutProg w (fun _ => 0))^[3] c = c' ∧
      BStart s0 Y N D S Yb lim c' ∧
      (∀ j < 3, ((wrStep layoutProg w (fun _ => 0))^[j] c).pc < layoutProg.length) := by
  let c1 : WRCfg := { c with pc := 19 }
  have q1 : wrStep layoutProg w (fun _ => 0) c = c1 := by
    rw [step_jlt (s := c) (pc := 18) h.pc lay_18]
    have hlt : ¬ c.reg 7 < c.reg 8 := by rw [h.r7, h.r8]; omega
    simp [c1, hlt]
  let c2 : WRCfg := { c1 with pc := 26 }
  have q2 : wrStep layoutProg w (fun _ => 0) c1 = c2 := step_jmp (s := c1) (pc := 19) rfl lay_19
  let c3 : WRCfg := { c2 with pc := 27, reg := Function.update c2.reg 7 (0 % 2 ^ w) }
  have q3 : wrStep layoutProg w (fun _ => 0) c2 = c3 := step_const (s := c2) (pc := 26) rfl lay_26
  have hrun : (wrStep layoutProg w (fun _ => 0))^[3] c = c3 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2,
      Function.iterate_succ_apply, q3]
    rfl
  refine ⟨c3, hrun, ?_, ?_⟩
  · refine BStart.mk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [c3, c2, c1, h.r0, h.r1, h.r2, h.r5, h.r6, h.r7, h.r8, h.r14, h.mem]
  · have e1 : (wrStep layoutProg w (fun _ => 0))^[1] c = c1 := by simpa using q1
    have e2 : (wrStep layoutProg w (fun _ => 0))^[1] c1 = c2 := by simpa using q2
    have e3 : (wrStep layoutProg w (fun _ => 0))^[1] c2 = c3 := by simpa using q3
    have e12 := iterate_trans e1 e2
    intro j hj
    interval_cases j
    · simp [h.pc, layoutProg_length]
    · rw [e1]; simp [c1, layoutProg_length]
    · rw [e12]; simp [c2, layoutProg_length]

/-- The copy loop, run for all remaining iterations. -/
lemma phaseA_loop {w : ℕ} (s0 : WRCfg) (Y : List ℕ) (N D S Yb lim : ℕ)
    (hYlen : Y.length = lim) (hYbS : Yb + lim ≤ S) (hSw : S + lim < 2 ^ w)
    (hYw : ∀ z ∈ Y, z < 2 ^ w) (hs0 : ∀ i < lim, s0.mem (Yb + i) = Y.getD i 0) :
    ∀ (n k : ℕ) (c : WRCfg), k + n = lim → AInv s0 Y N D S Yb lim k c →
      ∃ c', (wrStep layoutProg w (fun _ => 0))^[7 * n + 3] c = c' ∧
        BStart s0 Y N D S Yb lim c' ∧
        (∀ j < 7 * n + 3, ((wrStep layoutProg w (fun _ => 0))^[j] c).pc < layoutProg.length) := by
  intro n
  induction n with
  | zero =>
    intro k c hk h
    have hk' : k = lim := by omega
    subst k
    simpa using phaseA_finish s0 Y N D S Yb lim c h
  | succ n ih =>
    intro k c hk h
    have hklt : k < lim := by omega
    obtain ⟨c1, hrun1, hinv1, hpc1⟩ :=
      phaseA_step s0 Y N D S Yb lim k c h hklt hYlen hYbS hSw hYw hs0
    have hk1 : (k + 1) + n = lim := by omega
    obtain ⟨c2, hrun2, hinv2, hpc2⟩ := ih (k + 1) c1 hk1 hinv1
    refine ⟨c2, ?_, hinv2, ?_⟩
    · rw [show 7 * (n + 1) + 3 = 7 + (7 * n + 3) by ring]
      exact iterate_trans hrun1 hrun2
    · intro j hj
      by_cases hj7 : j < 7
      · exact hpc1 j hj7
      · have hjc : j = 7 + (j - 7) := by omega
        rw [hjc]
        rw [show (wrStep layoutProg w (fun _ => 0))^[7 + (j - 7)] c =
          (wrStep layoutProg w (fun _ => 0))^[j - 7] c1 from by
            rw [Nat.add_comm, Function.iterate_add_apply, hrun1]]
        exact hpc2 (j - 7) (by omega)


/-- Invariant of the transpose loop. -/
structure BInv (s0 : WRCfg) (Y Ycol : List ℕ) (N D S Yb lim k : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 27
  r0 : c.reg 0 = s0.reg 0
  r1 : c.reg 1 = N
  r2 : c.reg 2 = D
  r5 : c.reg 5 = S
  r6 : c.reg 6 = Yb
  r7 : c.reg 7 = k
  r8 : c.reg 8 = lim
  r14 : c.reg 14 = 1
  mem : c.mem = MemBlock (MemBlock s0.mem Y S lim) Ycol Yb k

/-- Final state of the layout program. -/
structure BOut (s0 : WRCfg) (Y Ycol : List ℕ) (N D S Yb lim : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 41
  r0 : c.reg 0 = s0.reg 0
  r1 : c.reg 1 = N
  r2 : c.reg 2 = D
  r5 : c.reg 5 = S
  r6 : c.reg 6 = Yb
  r7 : c.reg 7 = lim
  r8 : c.reg 8 = lim
  r14 : c.reg 14 = 1
  mem : c.mem = MemBlock (MemBlock s0.mem Y S lim) Ycol Yb lim

/-- One iteration of the transpose loop. -/
lemma phaseB_step {w : ℕ} (s0 : WRCfg) (Y Ycol : List ℕ) (N D S Yb lim k : ℕ) (c : WRCfg)
    (h : BInv s0 Y Ycol N D S Yb lim k c) (hk : k < lim)
    (hDpos : 0 < D)
    (hYlen : Y.length = lim)
    (hYbS : Yb + lim ≤ S)
    (hSw : S + lim < 2 ^ w)
    (hYw : ∀ z ∈ Y, z < 2 ^ w)
    (hYcolw : ∀ z ∈ Ycol, z < 2 ^ w)
    (hYcol : ∀ i < lim, Y.getD ((i % D) * N + i / D) 0 = Ycol.getD i 0)
    (hsrc : ∀ i < lim, (i % D) * N + i / D < lim)
    (hYcolLen : Ycol.length = lim) :
    ∃ c', (wrStep layoutProg w (fun _ => 0))^[12] c = c' ∧
      BInv s0 Y Ycol N D S Yb lim (k + 1) c' ∧
      (∀ j < 12, ((wrStep layoutProg w (fun _ => 0))^[j] c).pc < layoutProg.length) := by
  have hkD : k / D ≤ k := Nat.div_le_self k D
  have hqD : k / D * D ≤ k := Nat.div_mul_le_self k D
  have hqk : k / D ≤ lim := by omega
  have hqDk : k / D * D ≤ lim := by omega
  have hqDw : k / D * D < 2 ^ w := by omega
  have hqw : k / D < 2 ^ w := by omega
  have hqw' : k / D % 2 ^ w = k / D := Nat.mod_eq_of_lt hqw
  have hqDw' : k / D * D % 2 ^ w = k / D * D := Nat.mod_eq_of_lt hqDw
  have hmod_eq : k - k / D * D = k % D := by
    have h := Nat.mod_add_div k D
    rw [Nat.mul_comm (k / D) D]
    omega
  have hmodw : k % D < 2 ^ w := by
    have := Nat.mod_lt k hDpos
    omega
  have hmodw' : k % D % 2 ^ w = k % D := Nat.mod_eq_of_lt hmodw
  have hsrc_lt : (k % D) * N + k / D < lim := hsrc k hk
  have hsrcw : (k % D) * N + k / D < 2 ^ w := by omega
  have hsrcw' : ((k % D) * N + k / D) % 2 ^ w = (k % D) * N + k / D :=
    Nat.mod_eq_of_lt hsrcw
  have hmulNw : (k % D) * N < 2 ^ w := by omega
  have hmulNw' : (k % D) * N % 2 ^ w = (k % D) * N := Nat.mod_eq_of_lt hmulNw
  have hSkw : S + ((k % D) * N + k / D) < 2 ^ w := by omega
  have hSkw' : (S + ((k % D) * N + k / D)) % 2 ^ w = S + ((k % D) * N + k / D) :=
    Nat.mod_eq_of_lt hSkw
  have hYbkw : Yb + k < 2 ^ w := by omega
  have hYbkw' : (Yb + k) % 2 ^ w = Yb + k := Nat.mod_eq_of_lt hYbkw
  have hk1w : k + 1 < 2 ^ w := by omega
  have hk1w' : (k + 1) % 2 ^ w = k + 1 := Nat.mod_eq_of_lt hk1w
  have hYcolval : Ycol.getD k 0 < 2 ^ w := by
    have hkY : k < Ycol.length := by rw [hYcolLen]; exact hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkY]
    exact hYcolw _ (List.getElem_mem hkY)
  have hYcolval' : Ycol[k]?.getD 0 < 2 ^ w := by
    simpa [List.getD_eq_getElem?_getD] using hYcolval
  have hYget : Y.getD ((k % D) * N + k / D) 0 = Ycol.getD k 0 := hYcol k hk
  -- test (jump because k < lim)
  let c1 : WRCfg := { c with pc := 29 }
  have q1 : wrStep layoutProg w (fun _ => 0) c = c1 := by
    rw [step_jlt (s := c) (pc := 27) h.pc lay_27]
    have hlt : c.reg 7 < c.reg 8 := by rw [h.r7, h.r8]; exact hk
    simp [c1, hlt]
  let c2 : WRCfg := { c1 with pc := 30, reg := Function.update c1.reg 11 (c1.reg 7 / c1.reg 2 % 2 ^ w) }
  have q2 : wrStep layoutProg w (fun _ => 0) c1 = c2 := step_div (s := c1) (pc := 29) rfl lay_29
  have hc2_11 : c2.reg 11 = k / D := by
    show c1.reg 7 / c1.reg 2 % 2 ^ w = k / D
    rw [show c1.reg 7 = k from h.r7, show c1.reg 2 = D from h.r2, hqw']
  have hc2_2 : c2.reg 2 = D := by simp [c2, c1, h.r2]
  let c3 : WRCfg := { c2 with pc := 31, reg := Function.update c2.reg 12 ((c2.reg 11 * c2.reg 2) % 2 ^ w) }
  have q3 : wrStep layoutProg w (fun _ => 0) c2 = c3 := step_mul (s := c2) (pc := 30) rfl lay_30
  have hc3_12 : c3.reg 12 = k / D * D := by
    show (c2.reg 11 * c2.reg 2) % 2 ^ w = k / D * D
    rw [hc2_11, hc2_2, hqDw']
  have hc3_7 : c3.reg 7 = k := by simp [c3, c2, c1, h.r7]
  let c4 : WRCfg := { c3 with pc := 32, reg := Function.update c3.reg 12 ((c3.reg 7 - c3.reg 12) % 2 ^ w) }
  have q4 : wrStep layoutProg w (fun _ => 0) c3 = c4 := step_sub (s := c3) (pc := 31) rfl lay_31
  have hc4_12 : c4.reg 12 = k % D := by
    show (c3.reg 7 - c3.reg 12) % 2 ^ w = k % D
    rw [hc3_7, hc3_12, hmod_eq, hmodw']
  have hc4_1 : c4.reg 1 = N := by simp [c4, c3, c2, c1, h.r1]
  let c5 : WRCfg := { c4 with pc := 33, reg := Function.update c4.reg 13 ((c4.reg 12 * c4.reg 1) % 2 ^ w) }
  have q5 : wrStep layoutProg w (fun _ => 0) c4 = c5 := step_mul (s := c4) (pc := 32) rfl lay_32
  have hc5_13 : c5.reg 13 = (k % D) * N := by
    show (c4.reg 12 * c4.reg 1) % 2 ^ w = (k % D) * N
    rw [hc4_12, hc4_1, hmulNw']
  have hc5_11 : c5.reg 11 = k / D := by simp [c5, c4, c3, c2, c1, h.r7, h.r2, hqw']
  let c6 : WRCfg := { c5 with pc := 34, reg := Function.update c5.reg 13 ((c5.reg 13 + c5.reg 11) % 2 ^ w) }
  have q6 : wrStep layoutProg w (fun _ => 0) c5 = c6 := step_add (s := c5) (pc := 33) rfl lay_33
  have hc6_13 : c6.reg 13 = (k % D) * N + k / D := by
    show (c5.reg 13 + c5.reg 11) % 2 ^ w = (k % D) * N + k / D
    rw [hc5_13, hc5_11, hsrcw']
  have hc6_5 : c6.reg 5 = S := by simp [c6, c5, c4, c3, c2, c1, h.r5]
  let c7 : WRCfg := { c6 with pc := 35, reg := Function.update c6.reg 9 ((c6.reg 5 + c6.reg 13) % 2 ^ w) }
  have q7 : wrStep layoutProg w (fun _ => 0) c6 = c7 := step_add (s := c6) (pc := 34) rfl lay_34
  have hc7_9 : c7.reg 9 = S + ((k % D) * N + k / D) := by
    show (c6.reg 5 + c6.reg 13) % 2 ^ w = S + ((k % D) * N + k / D)
    rw [hc6_5, hc6_13, hSkw']
  let c8 : WRCfg := { c7 with pc := 36, reg := Function.update c7.reg 10 (c7.mem (c7.reg 9) % 2 ^ w) }
  have q8 : wrStep layoutProg w (fun _ => 0) c7 = c8 := step_load (s := c7) (pc := 35) rfl lay_35
  have hmem_outer : c.mem (S + ((k % D) * N + k / D)) =
      (MemBlock s0.mem Y S lim) (S + ((k % D) * N + k / D)) := by
    rw [h.mem]
    have hlt : ¬ S + ((k % D) * N + k / D) < Yb + k := by omega
    simp [MemBlock, hlt]
  have hmem_inner : (MemBlock s0.mem Y S lim) (S + ((k % D) * N + k / D)) =
      Y.getD ((k % D) * N + k / D) 0 := by
    have hlt1 : ¬ S + ((k % D) * N + k / D) < S := by omega
    have hlt2 : S + ((k % D) * N + k / D) < S + lim := by omega
    simp [MemBlock, hlt1, hlt2, Nat.add_sub_cancel_left]
  have hc8_10 : c8.reg 10 = Ycol.getD k 0 := by
    show c7.mem (c7.reg 9) % 2 ^ w = Ycol.getD k 0
    rw [hc7_9, show c7.mem = c.mem from rfl, hmem_outer, hmem_inner, hYget]
    exact Nat.mod_eq_of_lt hYcolval
  have hc8_6 : c8.reg 6 = Yb := by simp [c8, c7, c6, c5, c4, c3, c2, c1, h.r6]
  have hc8_7 : c8.reg 7 = k := by simp [c8, c7, c6, c5, c4, c3, c2, c1, h.r7]
  let c9 : WRCfg := { c8 with pc := 37, reg := Function.update c8.reg 9 ((c8.reg 6 + c8.reg 7) % 2 ^ w) }
  have q9 : wrStep layoutProg w (fun _ => 0) c8 = c9 := step_add (s := c8) (pc := 36) rfl lay_36
  have hc9_9 : c9.reg 9 = Yb + k := by
    show (c8.reg 6 + c8.reg 7) % 2 ^ w = Yb + k
    rw [hc8_6, hc8_7, hYbkw']
  let c10 : WRCfg := { c9 with pc := 38, mem := Function.update c9.mem (c9.reg 9) (c9.reg 10) }
  have q10 : wrStep layoutProg w (fun _ => 0) c9 = c10 := step_store (s := c9) (pc := 37) rfl lay_37
  have hc9_10 : c9.reg 10 = Ycol.getD k 0 := by simp [c9, hc8_10]
  let c11 : WRCfg := { c10 with pc := 39, reg := Function.update c10.reg 7 ((c10.reg 7 + c10.reg 14) % 2 ^ w) }
  have q11 : wrStep layoutProg w (fun _ => 0) c10 = c11 := step_add (s := c10) (pc := 38) rfl lay_38
  have hc10_7 : c10.reg 7 = k := by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r7]
  have hc10_14 : c10.reg 14 = 1 := by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r14]
  have hc11_7 : c11.reg 7 = k + 1 := by
    show (c10.reg 7 + c10.reg 14) % 2 ^ w = k + 1
    rw [hc10_7, hc10_14, hk1w']
  let c12 : WRCfg := { c11 with pc := 27 }
  have q12 : wrStep layoutProg w (fun _ => 0) c11 = c12 := step_jmp (s := c11) (pc := 39) rfl lay_39
  have hrun : (wrStep layoutProg w (fun _ => 0))^[12] c = c12 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2,
      Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4,
      Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6,
      Function.iterate_succ_apply, q7, Function.iterate_succ_apply, q8,
      Function.iterate_succ_apply, q9, Function.iterate_succ_apply, q10,
      Function.iterate_succ_apply, q11, Function.iterate_succ_apply, q12]
    rfl
  have hmem : c12.mem = MemBlock (MemBlock s0.mem Y S lim) Ycol Yb (k + 1) := by
    have hc9_mem : c9.mem = MemBlock (MemBlock s0.mem Y S lim) Ycol Yb k := by
      rw [show c9.mem = c.mem from rfl]
      exact h.mem
    have hc10_mem : c10.mem = Function.update (MemBlock (MemBlock s0.mem Y S lim) Ycol Yb k)
        (Yb + k) (Ycol.getD k 0) := by
      rw [show c10.mem = Function.update c9.mem (c9.reg 9) (c9.reg 10) from rfl,
        hc9_9, hc9_10, hc9_mem]
    rw [show c12.mem = c10.mem from rfl, hc10_mem]
    exact memBlock_update (MemBlock s0.mem Y S lim) Ycol Yb k (by rw [hYcolLen]; exact hk)
  refine ⟨c12, hrun, ?_, ?_⟩
  · refine BInv.mk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmem
    · simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r0]
    · simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r1]
    · simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r2]
    · simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r5]
    · simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r6]
    · rw [show c12.reg 7 = c11.reg 7 from rfl, hc11_7]
    · simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r8]
    · simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, h.r14]
  · have e1 : (wrStep layoutProg w (fun _ => 0))^[1] c = c1 := by simpa using q1
    have e2 : (wrStep layoutProg w (fun _ => 0))^[1] c1 = c2 := by simpa using q2
    have e3 : (wrStep layoutProg w (fun _ => 0))^[1] c2 = c3 := by simpa using q3
    have e4 : (wrStep layoutProg w (fun _ => 0))^[1] c3 = c4 := by simpa using q4
    have e5 : (wrStep layoutProg w (fun _ => 0))^[1] c4 = c5 := by simpa using q5
    have e6 : (wrStep layoutProg w (fun _ => 0))^[1] c5 = c6 := by simpa using q6
    have e7 : (wrStep layoutProg w (fun _ => 0))^[1] c6 = c7 := by simpa using q7
    have e8 : (wrStep layoutProg w (fun _ => 0))^[1] c7 = c8 := by simpa using q8
    have e9 : (wrStep layoutProg w (fun _ => 0))^[1] c8 = c9 := by simpa using q9
    have e10 : (wrStep layoutProg w (fun _ => 0))^[1] c9 = c10 := by simpa using q10
    have e11 : (wrStep layoutProg w (fun _ => 0))^[1] c10 = c11 := by simpa using q11
    have e12 : (wrStep layoutProg w (fun _ => 0))^[1] c11 = c12 := by simpa using q12
    have e12' := iterate_trans e1 e2
    have e123 := iterate_trans e12' e3
    have e1234 := iterate_trans e123 e4
    have e12345 := iterate_trans e1234 e5
    have e123456 := iterate_trans e12345 e6
    have e1234567 := iterate_trans e123456 e7
    have e12345678 := iterate_trans e1234567 e8
    have e123456789 := iterate_trans e12345678 e9
    have e12345678910 := iterate_trans e123456789 e10
    have e1234567891011 := iterate_trans e12345678910 e11
    intro j hj
    interval_cases j
    · simp [h.pc, layoutProg_length]
    · rw [e1]; simp [c1, layoutProg_length]
    · rw [e12']; simp [c2, layoutProg_length]
    · rw [e123]; simp [c3, layoutProg_length]
    · rw [e1234]; simp [c4, layoutProg_length]
    · rw [e12345]; simp [c5, layoutProg_length]
    · rw [e123456]; simp [c6, layoutProg_length]
    · rw [e1234567]; simp [c7, layoutProg_length]
    · rw [e12345678]; simp [c8, layoutProg_length]
    · rw [e123456789]; simp [c9, layoutProg_length]
    · rw [e12345678910]; simp [c10, layoutProg_length]
    · rw [e1234567891011]; simp [c11, layoutProg_length]

/-- The final test of the transpose loop and the fall-through to the end of the program. -/
lemma phaseB_finish {w : ℕ} (s0 : WRCfg) (Y Ycol : List ℕ) (N D S Yb lim : ℕ) (c : WRCfg)
    (h : BInv s0 Y Ycol N D S Yb lim lim c) :
    ∃ c', (wrStep layoutProg w (fun _ => 0))^[3] c = c' ∧
      BOut s0 Y Ycol N D S Yb lim c' ∧
      (∀ j < 3, ((wrStep layoutProg w (fun _ => 0))^[j] c).pc < layoutProg.length) := by
  let c1 : WRCfg := { c with pc := 28 }
  have q1 : wrStep layoutProg w (fun _ => 0) c = c1 := by
    rw [step_jlt (s := c) (pc := 27) h.pc lay_27]
    have hlt : ¬ c.reg 7 < c.reg 8 := by rw [h.r7, h.r8]; omega
    simp [c1, hlt]
  let c2 : WRCfg := { c1 with pc := 40 }
  have q2 : wrStep layoutProg w (fun _ => 0) c1 = c2 := step_jmp (s := c1) (pc := 28) rfl lay_28
  let c3 : WRCfg := { c2 with pc := 41, reg := Function.update c2.reg 19 (0 % 2 ^ w) }
  have q3 : wrStep layoutProg w (fun _ => 0) c2 = c3 := step_const (s := c2) (pc := 40) rfl lay_40
  have hrun : (wrStep layoutProg w (fun _ => 0))^[3] c = c3 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2,
      Function.iterate_succ_apply, q3]
    rfl
  refine ⟨c3, hrun, ?_, ?_⟩
  · refine BOut.mk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [c3, c2, c1, h.r0, h.r1, h.r2, h.r5, h.r6, h.r7, h.r8, h.r14, h.mem]
  · have e1 : (wrStep layoutProg w (fun _ => 0))^[1] c = c1 := by simpa using q1
    have e2 : (wrStep layoutProg w (fun _ => 0))^[1] c1 = c2 := by simpa using q2
    have e3 : (wrStep layoutProg w (fun _ => 0))^[1] c2 = c3 := by simpa using q3
    have e12 := iterate_trans e1 e2
    intro j hj
    interval_cases j
    · simp [h.pc, layoutProg_length]
    · rw [e1]; simp [c1, layoutProg_length]
    · rw [e12]; simp [c2, layoutProg_length]

/-- The transpose loop, run for all remaining iterations. -/
lemma phaseB_loop {w : ℕ} (s0 : WRCfg) (Y Ycol : List ℕ) (N D S Yb lim : ℕ)
    (hDpos : 0 < D) (hYlen : Y.length = lim) (hYbS : Yb + lim ≤ S)
    (hSw : S + lim < 2 ^ w) (hYw : ∀ z ∈ Y, z < 2 ^ w)
    (hYcolw : ∀ z ∈ Ycol, z < 2 ^ w)
    (hYcol : ∀ i < lim, Y.getD ((i % D) * N + i / D) 0 = Ycol.getD i 0)
    (hsrc : ∀ i < lim, (i % D) * N + i / D < lim)
    (hYcolLen : Ycol.length = lim) :
    ∀ (n k : ℕ) (c : WRCfg), k + n = lim → BInv s0 Y Ycol N D S Yb lim k c →
      ∃ c', (wrStep layoutProg w (fun _ => 0))^[12 * n + 3] c = c' ∧
        BOut s0 Y Ycol N D S Yb lim c' ∧
        (∀ j < 12 * n + 3, ((wrStep layoutProg w (fun _ => 0))^[j] c).pc < layoutProg.length) := by
  intro n
  induction n with
  | zero =>
    intro k c hk h
    have hk' : k = lim := by omega
    subst k
    simpa using phaseB_finish s0 Y Ycol N D S Yb lim c h
  | succ n ih =>
    intro k c hk h
    have hklt : k < lim := by omega
    obtain ⟨c1, hrun1, hinv1, hpc1⟩ :=
      phaseB_step s0 Y Ycol N D S Yb lim k c h hklt hDpos hYlen hYbS hSw hYw hYcolw hYcol hsrc hYcolLen
    have hk1 : (k + 1) + n = lim := by omega
    obtain ⟨c2, hrun2, hinv2, hpc2⟩ := ih (k + 1) c1 hk1 hinv1
    refine ⟨c2, ?_, hinv2, ?_⟩
    · rw [show 12 * (n + 1) + 3 = 12 + (12 * n + 3) by ring]
      exact iterate_trans hrun1 hrun2
    · intro j hj
      by_cases hj12 : j < 12
      · exact hpc1 j hj12
      · have hjc : j = 12 + (j - 12) := by omega
        rw [hjc]
        rw [show (wrStep layoutProg w (fun _ => 0))^[12 + (j - 12)] c =
          (wrStep layoutProg w (fun _ => 0))^[j - 12] c1 from by
            rw [Nat.add_comm, Function.iterate_add_apply, hrun1]]
        exact hpc2 (j - 12) (by omega)

lemma two_mul_lt_two_pow_of_ready {n w : ℕ}
    (hw : 4 * (Nat.log 2 (n + 1) + 1) ≤ w) :
    2 * n < 2 ^ w := by
  have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have h2 : n < 2 ^ (Nat.log 2 (n + 1) + 1) := by omega
  have h3 : 2 * n < 2 * 2 ^ (Nat.log 2 (n + 1) + 1) := by omega
  have h4 : 2 * 2 ^ (Nat.log 2 (n + 1) + 1) = 2 ^ (Nat.log 2 (n + 1) + 2) := by
    rw [show Nat.log 2 (n + 1) + 2 = (Nat.log 2 (n + 1) + 1) + 1 by omega, pow_succ]
    ring
  rw [h4] at h3
  have h5 : Nat.log 2 (n + 1) + 2 ≤ w := by omega
  exact lt_of_lt_of_le h3 (pow_le_pow_right₀ (by norm_num) h5)

/-! ## Generalized encoding bound -/

lemma padLevel_pos' {D : ℕ} (hD : 1 ≤ D) : 1 ≤ padLevel D := by
  unfold padLevel
  by_cases h : D ≤ 1
  · rw [if_pos h]
  · rw [if_neg h]
    omega

lemma levelCount_two_le' {c : ℝ} {D : ℕ} (hc : 1 < c) (hD : 1 ≤ D) :
    2 ≤ levelCount c D := by
  unfold levelCount
  have hm1 : (1 : ℝ) ≤ (padLevel D : ℝ) := by
    exact_mod_cast padLevel_pos' hD
  have h1 : ((1 : ℕ) : ℝ) < c * (padLevel D : ℝ) := by
    push_cast
    nlinarith
  have h2 : 1 < ⌈c * (padLevel D : ℝ)⌉₊ :=
    (Nat.lt_ceil (a := c * (padLevel D : ℝ)) (n := 1)).mpr h1
  omega

lemma levelCount_padLevel_le' {c : ℝ} {D : ℕ} (hc : 1 < c) (hD : 1 ≤ D) :
    padLevel D ≤ levelCount c D := by
  unfold levelCount
  have hm : (0 : ℝ) < (padLevel D : ℝ) := by
    have := padLevel_pos' hD
    exact_mod_cast this
  have hle : (padLevel D : ℝ) ≤ c * (padLevel D : ℝ) := by nlinarith
  have h2 : (padLevel D : ℝ) ≤ ((⌈c * (padLevel D : ℝ)⌉₊ : ℕ) : ℝ) :=
    hle.trans (Nat.le_ceil _)
  exact_mod_cast h2

lemma goodSetCount_le_two_pow' (c : ℝ) (D : ℕ) :
    goodSetCount c D ≤ 2 ^ levelCount c D := by
  unfold goodSetCount blockCount
  have h1 : Nat.choose (levelCount c D) (padLevel D) ≤ 2 ^ levelCount c D :=
    Nat.choose_le_two_pow _ _
  have h2 : Nat.choose (levelCount c D) (padLevel D) / 144 ≤ 2 ^ levelCount c D :=
    (Nat.div_le_self _ _).trans h1
  exact max_le Nat.one_le_two_pow h2

lemma padLevel_le_pow' (D : ℕ) : D ≤ 4 ^ padLevel D := by
  unfold padLevel
  by_cases h : D ≤ 1
  · rw [if_pos h]
    have : D = 1 ∨ D = 0 := by omega
    rcases this with rfl | rfl <;> norm_num
  · rw [if_neg h]
    have hlt := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (D - 1)
    have hD1 : D - 1 + 1 = D := by omega
    rw [← hD1]
    exact Nat.succ_le_of_lt hlt

lemma natCast_le_encodingOps' {c : ℝ} {N D : ℕ} (hc : 1 < c) (hN : 1 ≤ N) (hD : 1 ≤ D) :
    (N : ℝ) * (D : ℝ) ≤ encodingOps c N D := by
  have hm1 : 1 ≤ padLevel D := padLevel_pos' hD
  have hmL : padLevel D ≤ levelCount c D := levelCount_padLevel_le' hc hD
  have hL2 : 2 ≤ levelCount c D := levelCount_two_le' hc hD
  have hmpos : (0 : ℝ) < (padLevel D : ℝ) := by exact_mod_cast hm1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h4m : (D : ℝ) ≤ (4 : ℝ) ^ padLevel D := by exact_mod_cast padLevel_le_pow' D
  have hKg : (goodSetCount c D : ℝ) ≤ (2 : ℝ) ^ levelCount c D := by
    exact_mod_cast goodSetCount_le_two_pow' c D
  have hKgpos : (0 : ℝ) < (goodSetCount c D : ℝ) := by
    have : 0 < goodSetCount c D := by unfold goodSetCount; positivity
    exact_mod_cast this
  have hpowadd : (4 : ℝ) ^ padLevel D * (4 : ℝ) ^ (levelCount c D - padLevel D) =
      (4 : ℝ) ^ levelCount c D := by
    rw [← pow_add, Nat.add_sub_of_le hmL]
  have h8 : (2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ levelCount c D = (8 : ℝ) ^ levelCount c D := by
    rw [← mul_pow]; norm_num
  have h258 : (8 : ℝ) ^ levelCount c D ≤ (25 : ℝ) ^ levelCount c D :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hm1' : (1 : ℝ) ≤ (padLevel D : ℝ) := by exact_mod_cast hm1
  have key : (D : ℝ) ≤ (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D /
      ((2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ (levelCount c D - padLevel D)) := by
    rw [le_div_iff₀ (by positivity)]
    have step1 : (D : ℝ) * ((2 : ℝ) ^ levelCount c D *
        (4 : ℝ) ^ (levelCount c D - padLevel D))
        ≤ (4 : ℝ) ^ padLevel D * ((2 : ℝ) ^ levelCount c D *
          (4 : ℝ) ^ (levelCount c D - padLevel D)) := by
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ levelCount c D *
          (4 : ℝ) ^ (levelCount c D - padLevel D) := by positivity
      nlinarith
    have step2 : (4 : ℝ) ^ padLevel D * ((2 : ℝ) ^ levelCount c D *
        (4 : ℝ) ^ (levelCount c D - padLevel D))
        = (8 : ℝ) ^ levelCount c D := by
      rw [show (4 : ℝ) ^ padLevel D * ((2 : ℝ) ^ levelCount c D *
          (4 : ℝ) ^ (levelCount c D - padLevel D))
          = (2 : ℝ) ^ levelCount c D * ((4 : ℝ) ^ padLevel D *
            (4 : ℝ) ^ (levelCount c D - padLevel D)) by ring,
        hpowadd, h8]
    have step3 : (8 : ℝ) ^ levelCount c D ≤ (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D := by
      have h25pos : (0 : ℝ) < (25 : ℝ) ^ levelCount c D := by positivity
      nlinarith
    linarith
  unfold encodingOps
  rw [blockSize]
  push_cast
  have hden : (0 : ℝ) < (goodSetCount c D : ℝ) * (4 : ℝ) ^ (levelCount c D - padLevel D) := by
    positivity
  have hden2 : (0 : ℝ) < (2 : ℝ) ^ levelCount c D *
      (4 : ℝ) ^ (levelCount c D - padLevel D) := by positivity
  have hfrac : (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D * (N : ℝ) /
      ((2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ (levelCount c D - padLevel D))
      ≤ (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D * (N : ℝ) /
        ((goodSetCount c D : ℝ) * (4 : ℝ) ^ (levelCount c D - padLevel D)) := by
    apply div_le_div_of_nonneg_left
    · positivity
    · positivity
    · nlinarith [hKg, pow_pos (by norm_num : (0 : ℝ) < 4)
        (levelCount c D - padLevel D)]
  calc (N : ℝ) * (D : ℝ)
      ≤ (N : ℝ) * ((padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D /
          ((2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ (levelCount c D - padLevel D))) := by
        nlinarith [hNpos]
    _ = (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D * (N : ℝ) /
          ((2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ (levelCount c D - padLevel D)) := by ring
    _ ≤ _ := hfrac

/-! ## Membership of the column-major block -/

lemma colMajorY_mem_rowMajorYBlock {ε : ℝ} {K : ℕ} (x : PadInst ε K) {z : ℕ}
    (hz : z ∈ colMajorY x) : z ∈ rowMajorYBlock x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
  have hk' : k < x.N * x.D := by simpa using hk
  refine List.mem_iff_getElem.mpr ⟨(k % x.D) * x.N + k / x.D,
    by simpa [rowMajorYBlock_length] using transpose_src_lt x k hk', ?_⟩
  have hsrc : (k % x.D) * x.N + k / x.D < (rowMajorYBlock x).length := by
    simpa [rowMajorYBlock_length] using transpose_src_lt x k hk'
  have hklen : k < (colMajorY x).length := by simpa using hk
  have h := rowMajorYBlock_getD_transpose x k hk'
  rwa [List.getD_eq_getElem _ _ hsrc, List.getD_eq_getElem _ _ hklen] at h

lemma rowMajorYBlock_subset_enc {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    ∀ z ∈ rowMajorYBlock x, z ∈ x.enc := by
  intro z hz
  simp [padInst_enc_eq, List.mem_append, hz]

/-! ## Well-formedness of the layout program -/

lemma layout_wf : WFProgNoHalt layoutProg := by
  constructor
  · intro i ins t hi ht
    have hi' : i < 41 := by
      by_contra h
      have hnone : layoutProg[i]? = none := by
        rw [List.getElem?_eq_none_iff]
        rw [layoutProg_length]
        omega
      rw [hnone] at hi
      cases hi
    interval_cases i <;>
      (simp [layoutProg] at hi
       subst hi
       simp [wrJumpTarget, layoutProg_length] at ht ⊢ <;> omega)
  · intro i ins hi
    have hi' : i < 41 := by
      by_contra h
      have hnone : layoutProg[i]? = none := by
        rw [List.getElem?_eq_none_iff]
        rw [layoutProg_length]
        omega
      rw [hnone] at hi
      cases hi
    interval_cases i <;>
      (simp [layoutProg] at hi
       subst hi
       simp)

end
end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProgNoHalt A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (s : WRCfg),
        ReadyInput A.wc w x.enc s →
        ∃ (t : ℕ) (out : List ℕ),
          t ≤ wrBudget C (encodingOps c x.N x.D) ∧
          RunsThrough A.prog w s t out ∧
          out = bandedEnc x ∧
          ∀ z ∈ out, z < 2 ^ w := by
  intro K
  refine ⟨⟨layoutProg, 3⟩, 60, by norm_num, layout_wf, ?_⟩
  intro x w s hs
  obtain ⟨hw, hpc, hr0, hmem, hmemw⟩ := hs
  have hN : 1 ≤ x.N := by
    by_contra h
    have hzero : x.N = 0 := by omega
    have hz : (x.N : ℝ) ^ ε = 0 := by
      rw [hzero]
      simpa using Real.zero_rpow (ne_of_gt hε)
    have hle : (x.D : ℝ) ≤ 0 := by simpa [hz] using x.hD.2
    have hge : (1 : ℝ) ≤ (x.D : ℝ) := by exact_mod_cast x.hD.1
    linarith
  let N := x.N
  let D := x.D
  let p := x.pairs.length
  let lim := N * D
  let Yb := 3 + lim
  let S := 3 + 2 * lim + 2 * p
  let Y := rowMajorYBlock x
  let Ycol := colMajorY x
  have hlen : x.enc.length = S := by
    rw [pad_enc_length']
  have hlen_pos : 0 < x.enc.length := by omega
  have hm0 : s.mem 0 = N := by
    rw [hmem 0 (by omega)]
    simp [PadInst.enc, N]
  have hm1 : s.mem 1 = D := by
    rw [hmem 1 (by omega)]
    simp [PadInst.enc, D]
  have hm2 : s.mem 2 = p := by
    rw [hmem 2 (by omega)]
    simp [PadInst.enc, p]
  have hNw : N < 2 ^ w := by
    rw [← hm0]
    exact hmemw 0 (by omega)
  have hDw : D < 2 ^ w := by
    rw [← hm1]
    exact hmemw 1 (by omega)
  have hpw : p < 2 ^ w := by
    rw [← hm2]
    exact hmemw 2 (by omega)
  have h2len : 2 * x.enc.length < 2 ^ w := two_mul_lt_two_pow_of_ready hw
  have hSw : S < 2 ^ w := by
    rw [← hlen]
    omega
  have hlimS : lim ≤ S := by
    simp only [S, lim, N, D, p]
    omega
  have hSlim : S + lim < 2 ^ w := by
    have h2 : S + lim ≤ 2 * x.enc.length := by
      rw [hlen]
      omega
    omega
  have hYbS : Yb + lim ≤ S := by
    simp only [Yb, S, lim, N, D, p]
    omega
  have hYlen : Y.length = lim := by
    simp [Y, lim, N, D, rowMajorYBlock_length]
  have hs0 : ∀ i < lim, s.mem (Yb + i) = Y.getD i 0 := by
    intro i hi
    have hi' : i < x.N * x.D := by simpa [lim, N, D] using hi
    have ha : Yb + i < x.enc.length := by
      rw [hlen]
      simp only [Yb, S, lim, N, D, p]
      omega
    rw [hmem (Yb + i) ha]
    have h := enc_getD_Y x (a := Yb + i) (by
        simp only [Yb, lim, N, D]; omega) (by
        simp only [Yb, lim, N, D]; omega)
    rw [h]
    congr 1
    simp [Yb, lim, N, D]
  have hEncWords : ∀ z ∈ x.enc, z < 2 ^ w := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hz
    have h := hmemw a (by simpa using ha)
    rwa [hmem a (by simpa using ha), List.getD_eq_getElem _ _ ha] at h
  have hYw : ∀ z ∈ Y, z < 2 ^ w := by
    intro z hz
    exact hEncWords z (by simpa [Y] using rowMajorYBlock_subset_enc x z hz)
  have hYcolw : ∀ z ∈ Ycol, z < 2 ^ w := by
    intro z hz
    exact hYw z (by
      have h := colMajorY_mem_rowMajorYBlock x (by simpa [Ycol] using hz)
      simpa [Y] using h)
  have hYcol : ∀ i < lim, Y.getD ((i % D) * N + i / D) 0 = Ycol.getD i 0 := by
    intro i hi
    have hi' : i < x.N * x.D := by simpa [lim, N, D] using hi
    simpa [Y, Ycol, N, D] using rowMajorYBlock_getD_transpose x i hi'
  have hsrc : ∀ i < lim, (i % D) * N + i / D < lim := by
    intro i hi
    have hi' : i < x.N * x.D := by simpa [lim, N, D] using hi
    simpa [lim, N, D] using transpose_src_lt x i hi'
  have hYcolLen : Ycol.length = lim := by
    simp [Ycol, lim, N, D, colMajorY_length]
  -- setup
  obtain ⟨c18, hrun18, hinv18⟩ :=
    setup_run w N D p s hpc hm0 hm1 hm2 hNw hDw hpw hSw
  -- phase A
  have hAinv0 : AInv s Y N D S Yb lim 0 c18 := by
    refine AInv.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hinv18.pc
    · exact hinv18.r0
    · exact hinv18.r1
    · exact hinv18.r2
    · exact hinv18.r5
    · exact hinv18.r6
    · exact hinv18.r7
    · exact hinv18.r8
    · exact hinv18.r14
    · rw [hinv18.mem]
      exact (MemBlock_zero s.mem Y S).symm
  obtain ⟨cA, hrunA, hBstart, hpcA⟩ :=
    phaseA_loop (w := w) (s0 := s) (Y := Y) (N := N) (D := D) (S := S)
      (Yb := Yb) (lim := lim) hYlen hYbS hSlim hYw hs0 lim 0 c18 (by omega) hAinv0
  -- phase B
  have hBinv0 : BInv s Y Ycol N D S Yb lim 0 cA := by
    refine BInv.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hBstart.pc
    · exact hBstart.r0
    · exact hBstart.r1
    · exact hBstart.r2
    · exact hBstart.r5
    · exact hBstart.r6
    · exact hBstart.r7
    · exact hBstart.r8
    · exact hBstart.r14
    · rw [hBstart.mem]
      exact (MemBlock_zero (MemBlock s.mem Y S lim) Ycol Yb).symm
  obtain ⟨cB, hrunB, hBout, hpcB⟩ :=
    phaseB_loop (w := w) (s0 := s) (Y := Y) (Ycol := Ycol) (N := N) (D := D)
      (S := S) (Yb := Yb) (lim := lim) x.hD.1 hYlen hYbS hSlim hYw hYcolw
      hYcol hsrc hYcolLen lim 0 cA (by omega) hBinv0
  -- composition
  let tA := 7 * lim + 3
  let tB := 12 * lim + 3
  let t := 18 + tA + tB
  have hrun1 : (wrStep layoutProg w (fun _ => 0))^[18 + tA] s = cA :=
    iterate_trans hrun18 hrunA
  have hrunAll : (wrStep layoutProg w (fun _ => 0))^[t] s = cB :=
    iterate_trans hrun1 hrunB
  -- final memory
  have hfinalMem : ∀ a < x.enc.length, cB.mem a = (bandedEnc x).getD a 0 := by
    intro a ha
    rw [hBout.mem]
    have hltS : a < S := hlen ▸ ha
    by_cases h1 : a < Yb
    · simp only [MemBlock, h1, hltS, if_true]
      rw [hmem a ha]
      exact enc_getD_lt_Yb x (by simpa [Yb, lim, N, D] using h1)
    · by_cases h2 : a < Yb + lim
      · have h2' : ¬ a < Yb := h1
        simp only [MemBlock, h2', h2, if_false, if_true]
        have hge : 3 + x.N * x.D ≤ a := by
          simp only [Yb, lim, N, D] at h1
          omega
        have hlt : a < 3 + x.N * x.D + x.N * x.D := by
          simp only [Yb, lim, N, D] at h2
          omega
        rw [bandedEnc_getD_Y x hge hlt]
      · have h2' : ¬ a < Yb := h1
        have h3 : ¬ a < Yb + lim := h2
        simp only [MemBlock, h2', h3, hltS, if_false, if_true]
        rw [hmem a ha]
        have hge : 3 + x.N * x.D + x.N * x.D ≤ a := by
          simp only [Yb, lim, N, D] at h3
          omega
        exact enc_getD_ge_Yb_add x hge ha
  have hout : wrOutput cB = bandedEnc x := by
    unfold wrOutput
    rw [hBout.r0, hr0]
    refine List.ext_getElem ?_ ?_
    · rw [List.length_map, List.length_range, hlen, bandedEnc_length']
    · intro k h1 h2
      have h1' : k < x.enc.length := by simpa using h1
      rw [List.getElem_map (f := cB.mem) (h := h1)]
      rw [List.getElem_range (h := by simpa using h1')]
      rw [← List.getD_eq_getElem (bandedEnc x) 0 h2]
      exact hfinalMem k h1'
  -- budget
  have hbudget : t ≤ wrBudget 60 (encodingOps c x.N x.D) := by
    have hT := natCast_le_encodingOps' (c := c) hc hN x.hD.1
    have hT' : (x.N : ℝ) * (x.D : ℝ) ≤ encodingOps c x.N x.D := by
      simpa [N, D] using hT
    unfold wrBudget
    apply Nat.le_floor
    have ht : (t : ℝ) =
        18 + (7 * ((N : ℝ) * (D : ℝ)) + 3) + (12 * ((N : ℝ) * (D : ℝ)) + 3) := by
      simp only [t, tA, tB, lim]
      push_cast
      ring
    have hND : ((N : ℝ) * (D : ℝ)) = (x.N : ℝ) * (x.D : ℝ) := by
      simp [N, D]
    rw [ht, hND]
    nlinarith
  -- minimality
  have hsplitA : ∀ j', (wrStep layoutProg w (fun _ => 0))^[18 + j'] s =
      (wrStep layoutProg w (fun _ => 0))^[j'] c18 := by
    intro j'
    rw [Nat.add_comm 18 j', Function.iterate_add_apply, hrun18]
  have hsplitB : ∀ j', (wrStep layoutProg w (fun _ => 0))^[(18 + tA) + j'] s =
      (wrStep layoutProg w (fun _ => 0))^[j'] cA := by
    intro j'
    rw [Nat.add_comm (18 + tA) j', Function.iterate_add_apply, hrun1]
  have hmin : ∀ j, j < t → ((wrStep layoutProg w (fun _ => 0))^[j] s).pc < layoutProg.length := by
    intro j hj
    by_cases hj18 : j < 18
    · have hle := setup_pc_le w N D p s hpc j (by omega)
      rw [layoutProg_length]
      omega
    · by_cases hjA : j < 18 + tA
      · have hj' : j = 18 + (j - 18) := by omega
        rw [hj', hsplitA]
        exact hpcA (j - 18) (by omega)
      · have hj' : j = (18 + tA) + (j - (18 + tA)) := by omega
        rw [hj', hsplitB]
        exact hpcB (j - (18 + tA)) (by omega)
  have hpcBlen : ((wrStep layoutProg w (fun _ => 0))^[t] s).pc = layoutProg.length := by
    rw [hrunAll, hBout.pc, layoutProg_length]
  have hout' : wrOutput ((wrStep layoutProg w (fun _ => 0))^[t] s) = bandedEnc x := by
    rw [hrunAll]
    exact hout
  have hOutWords : ∀ z ∈ bandedEnc x, z < 2 ^ w := by
    intro z hz
    rw [bandedEnc_eq] at hz
    simp only [List.mem_append] at hz
    rcases hz with ((hh | hX) | hY') | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hNw
      · exact hDw
      · exact hpw
    · exact hEncWords z (by
        rw [padInst_enc_eq]
        simp [List.mem_append, hX])
    · exact hEncWords z (by
        have h := colMajorY_mem_rowMajorYBlock x hY'
        simpa [Y] using rowMajorYBlock_subset_enc x z h)
    · exact hEncWords z (by
        rw [padInst_enc_eq]
        simp [List.mem_append, hp])
  exact ⟨t, bandedEnc x, hbudget, ⟨hpcBlen, hmin, hout'⟩, rfl, hOutWords⟩
