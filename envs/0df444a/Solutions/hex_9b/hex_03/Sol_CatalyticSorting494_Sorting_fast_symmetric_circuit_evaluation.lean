-- Prove2me | solution 1 for CatalyticSorting494.Sorting.fast_symmetric_circuit_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:21:06.919061+00:00
-- url     : https://prove2.me/submissions/dcd4be9a-04ce-4cc6-97e2-70aedbbe58ef

import Definitions.hex_b4.hex_a8.Def_CS494_T11U4
import Definitions.hex_e4.hex_1d.Def_CS494_T11U6

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
def lamOf (w d : ℕ) : ℕ := Nat.log 2 ((w + 1) * 2 ^ d + 2)
theorem lam_pos (w d : ℕ) : 1 ≤ lamOf w d := by
  unfold lamOf
  exact Nat.log_pos (by norm_num) (by nlinarith [Nat.one_le_two_pow (n := d)])
theorem T_pos (w d : ℕ) : 1 ≤ (w + 1) * 2 ^ d := by
  nlinarith [Nat.one_le_two_pow (n := d)]
theorem d_le_lam (w d : ℕ) : d ≤ lamOf w d := by
  unfold lamOf
  apply Nat.le_log_of_pow_le (by norm_num)
  nlinarith [Nat.one_le_two_pow (n := d)]
theorem wd_le_T (w d : ℕ) : w + d + 1 ≤ (w + 1) * 2 ^ d := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  nlinarith
theorem logwd_le_lam (w d : ℕ) : Nat.log 2 (w + d + 2) ≤ lamOf w d := by
  unfold lamOf
  apply Nat.log_mono_right
  have := wd_le_T w d
  omega
theorem capL_le_lam (w d : ℕ) : capL w d ≤ 2 * lamOf w d := by
  unfold capL
  have := logwd_le_lam w d
  have := lam_pos w d
  omega
theorem pow_capL_le (w d : ℕ) : 2 ^ capL w d ≤ 2 * (w + d + 2) := by
  unfold capL
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (x := w + d + 2) (by omega)
  omega
theorem pow_capL_le_T (w d : ℕ) : 2 ^ capL w d ≤ 6 * ((w + 1) * 2 ^ d) := by
  have := pow_capL_le w d
  have := wd_le_T w d
  have := T_pos w d
  omega
theorem capacity_le (w d : ℕ) :
    capacity w d ≤ 150 * ((w + 1) * 2 ^ d) * lamOf w d ^ 4 := by
  unfold capacity hBase
  set T := (w + 1) * 2 ^ d with hT
  set lam := lamOf w d
  set L := capL w d
  have hL : L ≤ 2 * lam := capL_le_lam w d
  have hP : 2 ^ L ≤ 6 * T := pow_capL_le_T w d
  have hd : d + 1 ≤ 2 * lam := by have := d_le_lam w d; have := lam_pos w d; omega
  have hw : w + d + 2 ≤ 3 * T := by have := wd_le_T w d; have := T_pos w d; omega
  have hl : 1 ≤ lam := lam_pos w d
  calc 2 ^ L + L * (2 ^ L * (d + 1) * (d + 1)) + L * (8 * L * (w + d + 2))
      ≤ 6 * T + (2 * lam) * (6 * T * (2 * lam) * (2 * lam)) +
          (2 * lam) * (8 * (2 * lam) * (3 * T)) := by gcongr
    _ = 6 * T + 48 * T * lam ^ 3 + 96 * T * lam ^ 2 := by ring
    _ ≤ 6 * T * lam ^ 4 + 48 * T * lam ^ 4 + 96 * T * lam ^ 4 := by
        have h2 : lam ^ 2 ≤ lam ^ 4 := Nat.pow_le_pow_right hl (by norm_num)
        have h3 : lam ^ 3 ≤ lam ^ 4 := Nat.pow_le_pow_right hl (by norm_num)
        have h0 : 1 ≤ lam ^ 4 := Nat.one_le_pow _ _ hl
        have e1 := Nat.mul_le_mul_left (6 * T) h0
        have e2 := Nat.mul_le_mul_left (48 * T) h3
        have e3 := Nat.mul_le_mul_left (96 * T) h2
        simp only [mul_one] at e1
        linarith
    _ = 150 * T * lam ^ 4 := by ring
theorem stepC_le (W S lam : ℕ) (h : W + S + 2 ≤ 20 * lam) (hl : 1 ≤ lam) :
    stepC W S ≤ 30000 * lam ^ 2 := by
  unfold stepC opCost ctlCost mBound
  have hm : Nat.log 2 (W + S + 2) ≤ W + S + 2 := Nat.log_le_self _ _
  calc (W + S + 2) * (16 * (Nat.log 2 (W + S + 2) + 2) + 1000) + 100
      ≤ (20 * lam) * (16 * (20 * lam + 2) + 1000) + 100 := by gcongr; omega
    _ ≤ 30000 * lam ^ 2 := by nlinarith
theorem time_le (w d : ℕ) :
    initCost 8 (capL w d) +
      2 ^ (d + 4) * (2000 * (8 * capL w d + 2) * (w + d + 1) * stepC (8 * capL w d) (d + 1) +
        100 * stepC (8 * capL w d) (d + 1)) ≤
      10 ^ 11 * ((w + 1) * 2 ^ d) * lamOf w d ^ 4 := by
  set T := (w + 1) * 2 ^ d with hT
  set lam := lamOf w d
  set L := capL w d
  have hL : L ≤ 2 * lam := capL_le_lam w d
  have hl : 1 ≤ lam := lam_pos w d
  have hd : d ≤ lam := d_le_lam w d
  have hsc : stepC (8 * L) (d + 1) ≤ 30000 * lam ^ 2 := stepC_le _ _ _ (by omega) hl
  have hwd : (w + d + 1) * 2 ^ d ≤ 2 * T * lam := by
    have : w + d + 1 ≤ (w + 1) * (d + 1) := by nlinarith
    calc (w + d + 1) * 2 ^ d ≤ (w + 1) * (d + 1) * 2 ^ d := by gcongr
      _ = T * (d + 1) := by rw [hT]; ring
      _ ≤ T * (2 * lam) := by gcongr; omega
      _ = 2 * T * lam := by ring
  have h2d : 2 ^ d ≤ T := by rw [hT]; nlinarith
  have hi : initCost 8 L ≤ 6 * 10 ^ 7 * lam ^ 3 := by
    unfold initCost
    calc 10000 * (8 * L + 2) ^ 3 ≤ 10000 * (18 * lam) ^ 3 := by gcongr; omega
      _ ≤ 6 * 10 ^ 7 * lam ^ 3 := by ring_nf; omega
  have hT1 : 1 ≤ T := T_pos w d
  have h34 : lam ^ 3 ≤ lam ^ 4 := Nat.pow_le_pow_right hl (by norm_num)
  have h24 : lam ^ 2 ≤ lam ^ 4 := Nat.pow_le_pow_right hl (by norm_num)
  have hm : 2 ^ (d + 4) * (2000 * (8 * L + 2) * (w + d + 1) * stepC (8 * L) (d + 1) +
        100 * stepC (8 * L) (d + 1)) ≤
      16 * (2000 * (18 * lam) * (2 * T * lam) * (30000 * lam ^ 2) + 100 * T * (30000 * lam ^ 2)) := by
    rw [pow_add]
    calc 2 ^ d * 2 ^ 4 * (2000 * (8 * L + 2) * (w + d + 1) * stepC (8 * L) (d + 1) +
          100 * stepC (8 * L) (d + 1))
        = 16 * (2000 * (8 * L + 2) * ((w + d + 1) * 2 ^ d) * stepC (8 * L) (d + 1) +
            100 * 2 ^ d * stepC (8 * L) (d + 1)) := by ring
      _ ≤ 16 * (2000 * (18 * lam) * (2 * T * lam) * (30000 * lam ^ 2) +
            100 * T * (30000 * lam ^ 2)) := by gcongr; omega
  calc initCost 8 L + 2 ^ (d + 4) * (2000 * (8 * L + 2) * (w + d + 1) * stepC (8 * L) (d + 1) +
        100 * stepC (8 * L) (d + 1))
      ≤ 6 * 10 ^ 7 * lam ^ 3 +
          16 * (2000 * (18 * lam) * (2 * T * lam) * (30000 * lam ^ 2) +
            100 * T * (30000 * lam ^ 2)) := Nat.add_le_add hi hm
    _ = 6 * 10 ^ 7 * lam ^ 3 + 34560000000 * T * lam ^ 4 + 48000000 * T * lam ^ 2 := by ring
    _ ≤ 6 * 10 ^ 7 * (T * lam ^ 4) + 34560000000 * T * lam ^ 4 + 48000000 * T * lam ^ 4 := by
        have e1 : lam ^ 3 ≤ T * lam ^ 4 := le_trans h34 (Nat.le_mul_of_pos_left _ hT1)
        have e2 := Nat.mul_le_mul_left (48000000 * T) h24
        have e3 := Nat.mul_le_mul_left (6 * 10 ^ 7) e1
        linarith
    _ ≤ 10 ^ 11 * T * lam ^ 4 := by
        have : 0 ≤ T * lam ^ 4 := Nat.zero_le _
        nlinarith
theorem space_le (w d : ℕ) :
    peakBound (8 * capL w d) (d + 1) + 2 * (8 * capL w d) + 10 + mBound (8 * capL w d) (d + 1) ≤
      10 ^ 11 * (Nat.log 2 (w + 2) + d) := by
  have key : Nat.log 2 (w + d + 2) ≤ Nat.log 2 (w + 2) + d := by
    have h1 : w + d + 2 ≤ (w + 2) * 2 ^ d := by
      have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
      nlinarith
    have h2 : w + 2 < 2 ^ (Nat.log 2 (w + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : w + d + 2 < 2 ^ (Nat.log 2 (w + 2) + d + 1) := by
      calc w + d + 2 ≤ (w + 2) * 2 ^ d := h1
        _ < 2 ^ (Nat.log 2 (w + 2) + 1) * 2 ^ d := by
            exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos d)
        _ = 2 ^ (Nat.log 2 (w + 2) + d + 1) := by rw [← pow_add]; ring_nf
    have := Nat.log_lt_of_lt_pow (by omega) h3
    omega
  have hs1 : 1 ≤ Nat.log 2 (w + 2) := Nat.log_pos (by norm_num) (by omega)
  unfold peakBound cAddr mBound capL
  have hm := Nat.log_le_self 2 (8 * (Nat.log 2 (w + d + 2) + 1) + (d + 1) + 2)
  omega
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
def t11Machine : Machine := (Code.seq (initCode 8) (compile mainProg)).toMachine
theorem t11_main :
    ∃ (M : Machine) (c : ℕ → ℕ → ℕ) (A k : ℕ),
      ∀ (C : SymCircuit) (x : List Bool), C.WellFormed → x.length = C.numInputs →
        c C.wireCount C.depth ≤ softBound A k ((C.wireCount + 1) * 2 ^ C.depth) ∧
        ∀ z : List Bool, z.length = c C.wireCount C.depth →
          ComputesWithin M (C.encode x) z (C.eval x)
            (softBound A k ((C.wireCount + 1) * 2 ^ C.depth) : ℕ)
            (A * (Nat.log 2 (C.wireCount + 2) + C.depth)) := by
  refine ⟨t11Machine, capacity, 10 ^ 11, 4, ?_⟩
  intro C x hC hx
  have hlam : Nat.log 2 ((C.wireCount + 1) * 2 ^ C.depth + 2) = lamOf C.wireCount C.depth := rfl
  have hT0 : 0 ≤ (C.wireCount + 1) * 2 ^ C.depth * lamOf C.wireCount C.depth ^ 4 := Nat.zero_le _
  refine ⟨?_, ?_⟩
  · unfold softBound
    rw [hlam]
    have := capacity_le C.wireCount C.depth
    nlinarith
  · intro z hz
    have hLW : C.fieldWidth < 2 ^ (8 * C.fieldWidth) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    obtain ⟨d0, t0, he0, hr0, ht0⟩ := init_correct 8 C.fieldWidth (C.depth + 1) (by norm_num)
      (fw_pos C) (C.encode x) z (enc_unary C x) hLW
    obtain ⟨st', c, hrun, hdirty, hc⟩ := mainProg_correct C x (C.depth + 1) hC hx z hz le_rfl
    obtain ⟨d1, t1, he1, hr1, ht1⟩ := compile_correct hrun hr0
    obtain ⟨cfg, hcfg, hstep, hdirt, hsp⟩ :=
      toMachine_run (Code.seq (initCode 8) (compile mainProg)) _ _ _ _ (Exec.seq he0 he1)
    refine ⟨?_, t0 + t1, cfg, hcfg, hstep, ?_, ?_, ?_⟩
    · 
      rw [hz]
      have hb := fw_bound C
      have hw : C.outputs.length ≤ C.wireCount := by unfold SymCircuit.wireCount; omega
      have hcap : 2 ^ C.fieldWidth ≤ capacity C.wireCount C.depth := by
        unfold capacity hBase; rw [capL_eq]; omega
      simp only [SymCircuit.eval, List.length_map]
      omega
    · 
      have htime := time_le C.wireCount C.depth
      have hmb : t0 + t1 ≤ initCost 8 (capL C.wireCount C.depth) +
          2 ^ (C.depth + 4) * (2000 * (8 * capL C.wireCount C.depth + 2) *
            (C.wireCount + C.depth + 1) * stepC (8 * capL C.wireCount C.depth) (C.depth + 1) +
            100 * stepC (8 * capL C.wireCount C.depth) (C.depth + 1)) := by
        have : c ≤ mainBound C (C.depth + 1) := hc
        unfold mainBound stepBound wOf at this
        rw [capL_eq]
        omega
      have : t0 + t1 ≤ softBound (10 ^ 11) 4 ((C.wireCount + 1) * 2 ^ C.depth) := by
        unfold softBound; rw [hlam]; omega
      exact_mod_cast this
    · 
      have h1 := Rel.space_le hr1
      have h2 := space_le C.wireCount C.depth
      rw [capL_eq] at h2
      unfold wOf at h1
      have hs : Machine.cleanSpace cfg ≤ 10 ^ 11 * (Nat.log 2 (C.wireCount + 2) + C.depth) := by
        rw [hsp]; omega
      exact hs
    · rw [hdirt, hr1.dirty, hdirty]
end CS494
end

open CatalyticSorting494.Sorting in
theorem solution :
    ∃ (M : Machine) (c : ℕ → ℕ → ℕ) (A k : ℕ),
      ∀ (C : SymCircuit) (x : List Bool), C.WellFormed → x.length = C.numInputs →
        c C.wireCount C.depth ≤ softBound A k ((C.wireCount + 1) * 2 ^ C.depth) ∧
        ∀ z : List Bool, z.length = c C.wireCount C.depth →
          ComputesWithin M (C.encode x) z (C.eval x)
            (softBound A k ((C.wireCount + 1) * 2 ^ C.depth) : ℕ)
            (A * (Nat.log 2 (C.wireCount + 2) + C.depth)) :=
  CS494.t11_main
