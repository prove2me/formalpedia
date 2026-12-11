-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_rate_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:54:19.104055+00:00
-- url     : https://prove2.me/submissions/1a0c4621-1984-4749-ac5e-1122485de867

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation.RateArithmetic
private theorem log2Kernel_loop (M : ℕ) :
    ∀ rem k (s : ArithmeticState),
      M.log2 = k + rem →
      s.pc = 5 → s.halted = false → s.nr 0 = 0 → s.nr 15 = M →
      s.nr 16 = k → s.nr 17 = 2 ^ k → s.nr 18 = 1 →
      s.rr 60 = (k : ℝ) → s.rr 61 = 1 → 2 ^ k ≤ M →
      ∃ steps ≤ 6 * rem + 2,
        let a := (arithmeticStep log2Kernel)^[steps] s
        a.pc = 11 ∧ a.halted = false ∧ a.nr 16 = M.log2 ∧ a.rr 60 = (M.log2 : ℝ) ∧
        (∀ r, r < 16 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
        (∀ r, r ≠ 60 → r ≠ 61 → a.rr r = s.rr r) ∧
        a.nm = s.nm ∧ a.rm = s.rm := by
  intro rem
  induction rem with
  | zero =>
    intro k s hlog hpc hh h0 h15 h16 h17 h18 h60 h61 hpow
    have hk : k = M.log2 := by omega
    have hMpos : M ≠ 0 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
    have hlt : M < 2 ^ (k + 1) := by
      rw [hk, Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
    have hgt : ¬ 2 ^ k + 2 ^ k ≤ s.nr 15 := by
      rw [h15]; rw [pow_succ'] at hlt; omega
    have hrun : (arithmeticStep log2Kernel)^[2] s =
        {s with pc := 11, nr := Function.update s.nr 19 (2 ^ k + 2 ^ k)} := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      simp [arithmeticStep, log2Kernel, hpc, hh, h17, hgt]
    refine ⟨2, by omega, ?_⟩
    dsimp only; rw [hrun]
    refine ⟨rfl, hh, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · simp [Function.update_apply, h16, hk]
    · simp [h60, hk]
    · intro r hr; simp [Function.update_apply, show r ≠ 19 by omega]
  | succ rem ih =>
    intro k s hlog hpc hh h0 h15 h16 h17 h18 h60 h61 hpow
    have hMpos : M ≠ 0 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
    have hle_log : k + 1 ≤ M.log2 := by omega
    have hpow_next : 2 ^ (k + 1) ≤ M :=
      (Nat.pow_le_pow_right (by omega) hle_log).trans (Nat.log2_self_le hMpos)
    have hle' : 2 ^ k + 2 ^ k ≤ s.nr 15 := by
      rw [h15]; rw [pow_succ'] at hpow_next; omega
    have hp2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']; omega
    have hle'' : 2 ^ (k + 1) ≤ s.nr 15 := by rw [← hp2]; exact hle'
    have hkR : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    let nrA := Function.update (Function.update s.nr 19 (2 ^ (k + 1))) 17 (2 ^ (k + 1))
    let nr1 := Function.update nrA 16 (k + 1)
    let rr1 := Function.update s.rr 60 ((k + 1 : ℕ) : ℝ)
    have hrunA : (arithmeticStep log2Kernel)^[3] s = {s with pc := 8, nr := nrA} := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      simp [arithmeticStep, log2Kernel, hpc, hh, h17, hp2, hle'', h0]
      rfl
    have hrun : (arithmeticStep log2Kernel)^[6] s =
        {s with pc := 5, nr := nr1, rr := rr1} := by
      rw [show (6 : ℕ) = 3 + 3 by rfl, Function.iterate_add_apply, hrunA]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      have hA16 : nrA 16 = k := by simp [nrA, Function.update_apply, h16]
      have hA18 : nrA 18 = 1 := by simp [nrA, Function.update_apply, h18]
      simp [arithmeticStep, log2Kernel, hh, hA16, hA18, h60, h61]
      rw [hkR]
      exact ⟨rfl, rfl⟩
    set s1 := (arithmeticStep log2Kernel)^[6] s
    have hnr1_eq : ∀ r, r < 16 ∨ 20 ≤ r → s1.nr r = s.nr r := by
      intro r hr; rw [hrun]; dsimp only; simp [nr1, nrA, Function.update_apply]; split_ifs <;> omega
    have hrr1_eq : ∀ r, r ≠ 60 → r ≠ 61 → s1.rr r = s.rr r := by
      intro r hr60 _; rw [hrun]; dsimp only; simp [rr1, hr60]
    have hs1_pc : s1.pc = 5 := by rw [hrun]
    have hs1_hh : s1.halted = false := by rw [hrun]; exact hh
    have hs1_0 : s1.nr 0 = 0 := (hnr1_eq 0 (by omega)).trans h0
    have hs1_15 : s1.nr 15 = M := (hnr1_eq 15 (by omega)).trans h15
    have hs1_16 : s1.nr 16 = k + 1 := by rw [hrun]; simp [nr1]
    have hs1_17 : s1.nr 17 = 2 ^ (k + 1) := by rw [hrun]; simp [nr1, nrA]
    have hs1_18 : s1.nr 18 = 1 := by rw [hrun]; simp [nr1, nrA, h18]
    have hs1_60 : s1.rr 60 = ((k + 1 : ℕ) : ℝ) := by rw [hrun]; simp [rr1]
    have hs1_61 : s1.rr 61 = 1 := by rw [hrun]; simp [rr1, h61]
    obtain ⟨krec, hkrec, hpcR, hhR, h16R, h60R, hnrR, hrrR, hnmR, hrmR⟩ :=
      ih (k + 1) s1 (by omega) hs1_pc hs1_hh hs1_0 hs1_15 hs1_16 hs1_17 hs1_18
        hs1_60 hs1_61 hpow_next
    refine ⟨krec + 6, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨hpcR, hhR, h16R, h60R, ?_, ?_, ?_, ?_⟩
    · intro r hr; exact (hnrR r hr).trans (hnr1_eq r hr)
    · intro r hr60 hr61; exact (hrrR r hr60 hr61).trans (hrr1_eq r hr60 hr61)
    · exact hnmR.trans (by rw [hrun])
    · exact hrmR.trans (by rw [hrun])

private theorem log2Kernel_enter (M : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h15 : s.nr 15 = M) :
    let a := (arithmeticStep log2Kernel)^[5] s
    a.pc = 5 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 15 = M ∧
    a.nr 16 = 0 ∧ a.nr 17 = 1 ∧ a.nr 18 = 1 ∧
    a.rr 60 = 0 ∧ a.rr 61 = 1 ∧
    (∀ r, r < 16 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 61 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  let nr1 := Function.update (Function.update (Function.update s.nr 16 0) 17 1) 18 1
  let rr1 := Function.update (Function.update s.rr 60 0) 61 1
  have hrun : (arithmeticStep log2Kernel)^[5] s = {s with pc := 5, nr := nr1, rr := rr1} := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    simp [arithmeticStep, log2Kernel, hpc, hh, nr1, rr1, Function.update_apply]
  change (arithmeticStep log2Kernel)^[5] s = _ at hrun
  rw [hrun]
  refine ⟨rfl, hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [nr1, h0]
  · simp [nr1, h15]
  · simp [nr1]
  · simp [nr1]
  · simp [nr1]
  · simp [rr1]
  · simp [rr1]
  · intro r hr; simp [nr1, Function.update_apply]; split_ifs <;> omega
  · intro r hr60 hr61; simp [rr1, hr60, hr61]

theorem log2Kernel_correct (M : ℕ) (hM : 1 ≤ M) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h15 : s.nr 15 = M) :
    ∃ steps ≤ 6 * (M.log2 + 1) + 5,
      let a := (arithmeticStep log2Kernel)^[steps] s
      a.pc = 11 ∧ a.halted = false ∧ a.nr 16 = M.log2 ∧ a.rr 60 = (M.log2 : ℝ) ∧
      (∀ r, r < 16 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  have hpre := log2Kernel_enter M s hpc hh h0 h15
  set s1 := (arithmeticStep log2Kernel)^[5] s
  obtain ⟨k, hk, hpcR, hhR, h16R, h60R, hnrR, hrrR, hnmR, hrmR⟩ :=
    log2Kernel_loop M M.log2 0 s1 (by omega) hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1
      hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.1 (by simpa using hpre.2.2.2.2.2.2.2.1)
      hpre.2.2.2.2.2.2.2.2.1 hM
  refine ⟨k + 5, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  refine ⟨hpcR, hhR, h16R, h60R, ?_, ?_,
    hnmR.trans hpre.2.2.2.2.2.2.2.2.2.2.2.1, hrmR.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro r hr; exact (hnrR r hr).trans (hpre.2.2.2.2.2.2.2.2.2.1 r hr)
  · intro r hr60 hr61; exact (hrrR r hr60 hr61).trans (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr60 hr61)

private theorem natToReal_enter (depth x : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h13 : s.nr 13 = depth) (h15 : s.nr 15 = x) :
    let a := (arithmeticStep natToRealKernel)^[3] s
    a.pc = 3 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 17 = depth ∧ a.nr 15 = x ∧ a.rr 60 = 0 ∧
    (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, natToRealKernel, hpc, hh, h0, h13, h15,
      Function.update_apply] <;>
    (try (intro r hr; split_ifs <;> omega)) <;>
    (try (intro r hr60 _; simp [hr60]))

private theorem natToReal_branch_zero_take (s : ArithmeticState) (acc : ℝ)
    (hpc : s.pc = 11) (hh : s.halted = false)
    (h18 : s.nr 18 = 1) (h15 : s.nr 15 = 1) (h17 : s.nr 17 = 0)
    (h0 : s.nr 0 = 0) (h60 : s.rr 60 = acc) (h64 : s.rr 64 = 1) :
    let a := (arithmeticStep natToRealKernel)^[4] s
    a.pc = 17 ∧ a.halted = false ∧ a.rr 60 = acc + 1 ∧
    (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  have hle1 : s.nr 18 ≤ s.nr 15 := by omega
  have hle2 : s.nr 17 ≤ s.nr 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, natToRealKernel, hpc, hh,
      hle1, hle2, h18, h15, h17, h0, h60, h64, Function.update_apply] <;>
    (try (intro r hr; omega)) <;>
    (try (intro r hr60 _; simp [hr60]))

private theorem natToReal_branch_succ_take (s : ArithmeticState)
    (i rem pow2 : ℕ) (acc : ℝ)
    (hpc : s.pc = 11) (hh : s.halted = false)
    (h18 : s.nr 18 = pow2) (h15 : s.nr 15 = rem) (h17 : s.nr 17 = i + 1)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1)
    (h60 : s.rr 60 = acc) (h64 : s.rr 64 = (pow2 : ℝ))
    (hle : pow2 ≤ rem) :
    let a := (arithmeticStep natToRealKernel)^[6] s
    a.pc = 3 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 17 = i ∧ a.nr 15 = rem - pow2 ∧ a.rr 60 = acc + (pow2 : ℝ) ∧
    (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  let nr1 := Function.update s.nr 15 (rem - pow2)
  let nr2 := Function.update nr1 17 i
  let rr1 := Function.update s.rr 60 (acc + (pow2 : ℝ))
  have h17_1 : nr1 17 = i + 1 := by simp [nr1, h17]
  have h0_1 : nr1 0 = 0 := by simp [nr1, h0]
  have h16_1 : nr1 16 = 1 := by simp [nr1, h16]
  have hrun : (arithmeticStep natToRealKernel)^[6] s =
      {s with pc := 3, nr := nr2, rr := rr1} := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [show arithmeticStep natToRealKernel s = {s with pc := 12} from by
      simp [arithmeticStep, natToRealKernel, hpc, hh, h18, h15, hle]]
    rw [show arithmeticStep natToRealKernel {s with pc := 12} =
      {s with pc := 13, nr := nr1} from by
      simp [arithmeticStep, natToRealKernel, hh, h15, h18, nr1]]
    rw [show arithmeticStep natToRealKernel {s with pc := 13, nr := nr1} =
      {s with pc := 14, nr := nr1, rr := rr1} from by
      simp [arithmeticStep, natToRealKernel, hh, h60, h64, rr1]]
    rw [show arithmeticStep natToRealKernel {s with pc := 14, nr := nr1, rr := rr1} =
      {s with pc := 15, nr := nr1, rr := rr1} from by
      simp [arithmeticStep, natToRealKernel, hh, h17_1, h0_1]]
    rw [show arithmeticStep natToRealKernel {s with pc := 15, nr := nr1, rr := rr1} =
      {s with pc := 16, nr := nr2, rr := rr1} from by
      simp [arithmeticStep, natToRealKernel, hh, h17_1, h16_1, nr2]]
    simp [arithmeticStep, natToRealKernel, hh]
  change (arithmeticStep natToRealKernel)^[6] s = _ at hrun
  rw [hrun]
  refine ⟨rfl, hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [nr2, nr1, h0]
  · simp [nr2, nr1, h16]
  · simp [nr2]
  · simp [nr2, nr1]
  · simp [rr1]
  · intro r hr; simp [nr2, nr1, Function.update_apply]; split_ifs <;> omega
  · intro r hr60 _; simp [rr1, hr60]

private theorem natToReal_branch_succ_skip (s : ArithmeticState)
    (i rem pow2 : ℕ) (acc : ℝ)
    (hpc : s.pc = 11) (hh : s.halted = false)
    (h18 : s.nr 18 = pow2) (h15 : s.nr 15 = rem) (h17 : s.nr 17 = i + 1)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1) (h60 : s.rr 60 = acc)
    (hlt : rem < pow2) :
    let a := (arithmeticStep natToRealKernel)^[4] s
    a.pc = 3 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 17 = i ∧ a.nr 15 = rem ∧ a.rr 60 = acc ∧
    (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  let nr1 := Function.update s.nr 17 i
  have hrun : (arithmeticStep natToRealKernel)^[4] s = {s with pc := 3, nr := nr1} := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [show arithmeticStep natToRealKernel s = {s with pc := 14} from by
      simp [arithmeticStep, natToRealKernel, hpc, hh, h18, h15, hlt.not_ge]]
    rw [show arithmeticStep natToRealKernel {s with pc := 14} = {s with pc := 15} from by
      simp [arithmeticStep, natToRealKernel, hh, h17, h0]]
    rw [show arithmeticStep natToRealKernel {s with pc := 15} =
      {s with pc := 16, nr := nr1} from by
      simp [arithmeticStep, natToRealKernel, hh, h17, h16, nr1]]
    simp [arithmeticStep, natToRealKernel, hh]
  change (arithmeticStep natToRealKernel)^[4] s = _ at hrun
  rw [hrun]
  refine ⟨rfl, hh, ?_, ?_, ?_, ?_, h60, ?_, fun _ _ _ => rfl, rfl, rfl⟩
  · simp [nr1, h0]
  · simp [nr1, h16]
  · simp [nr1]
  · simp [nr1, h15]
  · intro r hr; dsimp [nr1]; exact Function.update_of_ne (by omega) _ _

private theorem natToReal_inner_step (j p : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 6) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1)
    (h18 : s.nr 18 = p) (h19 : s.nr 19 = j + 1)
    (h64 : s.rr 64 = (p : ℝ)) :
    let a := (arithmeticStep natToRealKernel)^[5] s
    a.pc = 6 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 18 = p + p ∧ a.nr 19 = j ∧ a.rr 64 = ((p + p : ℕ) : ℝ) ∧
    (∀ r, r ≠ 18 → r ≠ 19 → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  have hgt : ¬ s.nr 19 ≤ s.nr 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, natToRealKernel, hpc, hh, hgt,
      h0, h16, h18, h19, h64, Function.update_apply] <;>
    (try (push_cast; ring)) <;>
    (try (intro r hr18 hr19; split_ifs <;> omega)) <;>
    (try (intro r hr64; simp [hr64]))

private theorem natToReal_inner_loop (j p : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 6) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1)
    (h18 : s.nr 18 = p) (h19 : s.nr 19 = j)
    (h64 : s.rr 64 = (p : ℝ)) :
    let a := (arithmeticStep natToRealKernel)^[5 * j + 1] s
    a.pc = 11 ∧ a.halted = false ∧
      a.nr 18 = p * 2 ^ j ∧ a.rr 64 = ((p * 2 ^ j : ℕ) : ℝ) ∧
      (∀ r, r ≠ 18 → r ≠ 19 → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  induction j generalizing p s with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one, pow_zero, Nat.mul_one]
    have hle : s.nr 19 ≤ s.nr 0 := by omega
    simp [arithmeticStep, natToRealKernel, hpc, hh, hle, h18, h64]
  | succ j ih =>
    have hstep := natToReal_inner_step j p s hpc hh h0 h16 h18 h19 h64
    set s1 := (arithmeticStep natToRealKernel)^[5] s
    have hrec := ih (p + p) s1 hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
      hstep.2.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2.1
    rw [show 5 * (j + 1) + 1 = (5 * j + 1) + 5 by omega, Function.iterate_add_apply]
    refine ⟨hrec.1, hrec.2.1, ?_, ?_, ?_, ?_,
      hrec.2.2.2.2.2.2.1.trans hstep.2.2.2.2.2.2.2.2.2.1,
      hrec.2.2.2.2.2.2.2.trans hstep.2.2.2.2.2.2.2.2.2.2⟩
    · rw [hrec.2.2.1]; ring
    · rw [hrec.2.2.2.1]; push_cast; ring
    · intro r hr18 hr19
      exact (hrec.2.2.2.2.1 r hr18 hr19).trans (hstep.2.2.2.2.2.2.2.1 r hr18 hr19)
    · intro r hr64
      exact (hrec.2.2.2.2.2.1 r hr64).trans (hstep.2.2.2.2.2.2.2.2.1 r hr64)

private theorem natToReal_iter_head (i rem : ℕ) (acc : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 3) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1) (h17 : s.nr 17 = i)
    (h15 : s.nr 15 = rem) (h60 : s.rr 60 = acc) :
    let a := (arithmeticStep natToRealKernel)^[3] s
    a.pc = 6 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 17 = i ∧ a.nr 15 = rem ∧ a.nr 18 = 1 ∧ a.nr 19 = i ∧
    a.rr 60 = acc ∧ a.rr 64 = 1 ∧
    (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, natToRealKernel, hpc, hh, h0, h16, h17,
      h15, h60, Function.update_apply] <;>
    (try (intro r hr; split_ifs <;> omega)) <;>
    (try (intro r _ hr64; simp [hr64]))

private theorem natToReal_branch_zero_skip (s : ArithmeticState) (acc : ℝ)
    (hpc : s.pc = 11) (hh : s.halted = false)
    (h18 : s.nr 18 = 1) (h15 : s.nr 15 = 0) (h17 : s.nr 17 = 0)
    (h0 : s.nr 0 = 0) (h60 : s.rr 60 = acc) :
    let a := (arithmeticStep natToRealKernel)^[2] s
    a.pc = 17 ∧ a.halted = false ∧ a.rr 60 = acc ∧
    (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  have hgt : ¬ s.nr 18 ≤ s.nr 15 := by omega
  have hle : s.nr 17 ≤ s.nr 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, natToRealKernel, hpc, hh,
      hgt, hle, h17, h0, h60]

private theorem natToReal_outer_loop (i x : ℕ) (acc : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 3) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1) (h17 : s.nr 17 = i)
    (h15 : s.nr 15 = x) (h60 : s.rr 60 = acc)
    (hx : x < 2 ^ (i + 1)) :
    ∃ steps ≤ (i + 1) * (5 * i + 10),
      let a := (arithmeticStep natToRealKernel)^[steps] s
      a.pc = 17 ∧ a.halted = false ∧
      a.rr 60 = acc + (x : ℝ) ∧
      (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  induction i generalizing x acc s with
  | zero =>
    have hx0 : x = 0 ∨ x = 1 := by simp at hx; omega
    have hpre := natToReal_iter_head 0 x acc s hpc hh h0 h16 h17 h15 h60
    set s1 := (arithmeticStep natToRealKernel)^[3] s
    have hin := natToReal_inner_loop 0 1 s1 hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1
      hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 (by simpa using hpre.2.2.2.2.2.2.2.2.2.1)
    set s2 := (arithmeticStep natToRealKernel)^[5 * 0 + 1] s1
    have h18_2 : s2.nr 18 = 1 := by simpa [s2] using hin.2.2.1
    have h64_2 : s2.rr 64 = 1 := by simpa [s2] using hin.2.2.2.1
    have h15_2 : s2.nr 15 = x := (hin.2.2.2.2.1 15 (by omega) (by omega)).trans hpre.2.2.2.2.2.1
    have h17_2 : s2.nr 17 = 0 := (hin.2.2.2.2.1 17 (by omega) (by omega)).trans hpre.2.2.2.2.1
    have h0_2 : s2.nr 0 = 0 := (hin.2.2.2.2.1 0 (by omega) (by omega)).trans hpre.2.2.1
    have h60_2 : s2.rr 60 = acc := (hin.2.2.2.2.2.1 60 (by omega)).trans hpre.2.2.2.2.2.2.2.2.1
    rcases hx0 with rfl | rfl
    · have hbr := natToReal_branch_zero_skip s2 acc hin.1 hin.2.1 h18_2 h15_2 h17_2 h0_2 h60_2
      refine ⟨2 + ((5 * 0 + 1) + 3), by omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      refine ⟨hbr.1, hbr.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.cast_zero, add_zero]; exact hbr.2.2.1
      · intro r hr
        exact (hbr.2.2.2.1 r hr).trans ((hin.2.2.2.2.1 r (by omega) (by omega)).trans
          (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr))
      · intro r h60 h64
        exact (hbr.2.2.2.2.1 r h60 h64).trans ((hin.2.2.2.2.2.1 r h64).trans
          (hpre.2.2.2.2.2.2.2.2.2.2.2.1 r h60 h64))
      · exact hbr.2.2.2.2.2.1.trans (hin.2.2.2.2.2.2.1.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1)
      · exact hbr.2.2.2.2.2.2.trans (hin.2.2.2.2.2.2.2.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2)
    · have hbr := natToReal_branch_zero_take s2 acc hin.1 hin.2.1 h18_2 h15_2 h17_2 h0_2 h60_2 h64_2
      refine ⟨4 + ((5 * 0 + 1) + 3), by omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      refine ⟨hbr.1, hbr.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.cast_one]; exact hbr.2.2.1
      · intro r hr
        exact (hbr.2.2.2.1 r hr).trans ((hin.2.2.2.2.1 r (by omega) (by omega)).trans
          (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr))
      · intro r h60 h64
        exact (hbr.2.2.2.2.1 r h60 h64).trans ((hin.2.2.2.2.2.1 r h64).trans
          (hpre.2.2.2.2.2.2.2.2.2.2.2.1 r h60 h64))
      · exact hbr.2.2.2.2.2.1.trans (hin.2.2.2.2.2.2.1.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1)
      · exact hbr.2.2.2.2.2.2.trans (hin.2.2.2.2.2.2.2.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2)
  | succ i ih =>
    have hpre := natToReal_iter_head (i + 1) x acc s hpc hh h0 h16 h17 h15 h60
    set s1 := (arithmeticStep natToRealKernel)^[3] s
    have hin := natToReal_inner_loop (i + 1) 1 s1 hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1
      hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 (by simpa using hpre.2.2.2.2.2.2.2.2.2.1)
    set sin := (arithmeticStep natToRealKernel)^[5 * (i + 1) + 1] s1
    have h18_in : sin.nr 18 = 2 ^ (i + 1) := by simpa [sin] using hin.2.2.1
    have h64_in : sin.rr 64 = ((2 ^ (i + 1) : ℕ) : ℝ) := by simpa [sin] using hin.2.2.2.1
    have h0_in : sin.nr 0 = 0 := (hin.2.2.2.2.1 0 (by omega) (by omega)).trans hpre.2.2.1
    have h16_in : sin.nr 16 = 1 := (hin.2.2.2.2.1 16 (by omega) (by omega)).trans hpre.2.2.2.1
    have h17_in : sin.nr 17 = i + 1 := (hin.2.2.2.2.1 17 (by omega) (by omega)).trans hpre.2.2.2.2.1
    have h15_in : sin.nr 15 = x := (hin.2.2.2.2.1 15 (by omega) (by omega)).trans hpre.2.2.2.2.2.1
    have h60_in : sin.rr 60 = acc := (hin.2.2.2.2.2.1 60 (by omega)).trans hpre.2.2.2.2.2.2.2.2.1
    by_cases hle : 2 ^ (i + 1) ≤ x
    · have hafter := natToReal_branch_succ_take sin i x (2 ^ (i + 1)) acc
        hin.1 hin.2.1 h18_in h15_in h17_in h0_in h16_in h60_in h64_in hle
      set s2 := (arithmeticStep natToRealKernel)^[6] sin
      have hx' : x - 2 ^ (i + 1) < 2 ^ (i + 1) := by rw [pow_succ'] at hx; omega
      obtain ⟨krec, hkrec, hpcR, hhR, h60R, hnrR, hrrR, hnmR, hrmR⟩ :=
        ih (x - 2 ^ (i + 1)) (acc + ((2 ^ (i + 1) : ℕ) : ℝ)) s2
          hafter.1 hafter.2.1 hafter.2.2.1 hafter.2.2.2.1 hafter.2.2.2.2.1
          hafter.2.2.2.2.2.1 hafter.2.2.2.2.2.2.1 hx'
      refine ⟨krec + (6 + ((5 * (i + 1) + 1) + 3)), ?_, ?_⟩
      · have hbound : (i + 1) * (5 * i + 10) + (5 * (i + 1) + 10) ≤
            (i + 1 + 1) * (5 * (i + 1) + 10) := by
          rw [Nat.add_mul (i + 1) 1, Nat.one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) le_rfl
        omega
      · rw [Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply]
        refine ⟨hpcR, hhR, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h60R, Nat.cast_sub hle]; ring
        · intro r hr
          exact (hnrR r hr).trans ((hafter.2.2.2.2.2.2.2.1 r hr).trans
            ((hin.2.2.2.2.1 r (by omega) (by omega)).trans (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr)))
        · intro r hr60 hr64
          exact (hrrR r hr60 hr64).trans ((hafter.2.2.2.2.2.2.2.2.1 r hr60 hr64).trans
            ((hin.2.2.2.2.2.1 r hr64).trans (hpre.2.2.2.2.2.2.2.2.2.2.2.1 r hr60 hr64)))
        · exact hnmR.trans (hafter.2.2.2.2.2.2.2.2.2.1.trans
            (hin.2.2.2.2.2.2.1.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1))
        · exact hrmR.trans (hafter.2.2.2.2.2.2.2.2.2.2.trans
            (hin.2.2.2.2.2.2.2.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2))
    · have hlt : x < 2 ^ (i + 1) := by omega
      have hafter := natToReal_branch_succ_skip sin i x (2 ^ (i + 1)) acc
        hin.1 hin.2.1 h18_in h15_in h17_in h0_in h16_in h60_in hlt
      set s2 := (arithmeticStep natToRealKernel)^[4] sin
      obtain ⟨krec, hkrec, hpcR, hhR, h60R, hnrR, hrrR, hnmR, hrmR⟩ :=
        ih x acc s2 hafter.1 hafter.2.1 hafter.2.2.1 hafter.2.2.2.1 hafter.2.2.2.2.1
          hafter.2.2.2.2.2.1 hafter.2.2.2.2.2.2.1 hlt
      refine ⟨krec + (4 + ((5 * (i + 1) + 1) + 3)), ?_, ?_⟩
      · have hbound : (i + 1) * (5 * i + 10) + (5 * (i + 1) + 8) ≤
            (i + 1 + 1) * (5 * (i + 1) + 10) := by
          rw [Nat.add_mul (i + 1) 1, Nat.one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
        omega
      · rw [Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply]
        refine ⟨hpcR, hhR, h60R, ?_, ?_, ?_, ?_⟩
        · intro r hr
          exact (hnrR r hr).trans ((hafter.2.2.2.2.2.2.2.1 r hr).trans
            ((hin.2.2.2.2.1 r (by omega) (by omega)).trans (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr)))
        · intro r hr60 hr64
          exact (hrrR r hr60 hr64).trans ((hafter.2.2.2.2.2.2.2.2.1 r hr60 hr64).trans
            ((hin.2.2.2.2.2.1 r hr64).trans (hpre.2.2.2.2.2.2.2.2.2.2.2.1 r hr60 hr64)))
        · exact hnmR.trans (hafter.2.2.2.2.2.2.2.2.2.1.trans
            (hin.2.2.2.2.2.2.1.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.1))
        · exact hrmR.trans (hafter.2.2.2.2.2.2.2.2.2.2.trans
            (hin.2.2.2.2.2.2.2.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2))

theorem natToRealKernel_correct (depth x : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h13 : s.nr 13 = depth) (h15 : s.nr 15 = x)
    (hx : x < 2 ^ (depth + 1)) :
    ∃ steps ≤ 3 + (depth + 1) * (5 * depth + 10),
      let a := (arithmeticStep natToRealKernel)^[steps] s
      a.pc = 17 ∧ a.halted = false ∧ a.rr 60 = (x : ℝ) ∧
      (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  have hpre := natToReal_enter depth x s hpc hh h0 h13 h15
  set s1 := (arithmeticStep natToRealKernel)^[3] s
  obtain ⟨k, hk, hpc', hh', h60', hnr', hrr', hnm', hrm'⟩ :=
    natToReal_outer_loop depth x 0 s1
      hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hx
  refine ⟨k + 3, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  refine ⟨hpc', hh', by rw [h60']; simp, ?_, ?_,
    hnm'.trans hpre.2.2.2.2.2.2.2.2.2.1, hrm'.trans hpre.2.2.2.2.2.2.2.2.2.2⟩
  · intro r hr; exact (hnr' r hr).trans (hpre.2.2.2.2.2.2.2.1 r hr)
  · intro r hr60 hr64; exact (hrr' r hr60 hr64).trans (hpre.2.2.2.2.2.2.2.2.1 r hr60 hr64)
end AdaptiveRefresh.Main.RAMImplementation.RateArithmetic
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
theorem solution :
    (∀ (M : ℕ) (hM : 1 ≤ M) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h15 : s.nr 15 = M),
    ∃ steps ≤ 6 * (M.log2 + 1) + 5,
      let a := (arithmeticStep log2Kernel)^[steps] s
      a.pc = 11 ∧ a.halted = false ∧ a.nr 16 = M.log2 ∧ a.rr 60 = (M.log2 : ℝ) ∧
      (∀ r, r < 16 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm) ∧
    (∀ (depth x : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h13 : s.nr 13 = depth) (h15 : s.nr 15 = x)
    (hx : x < 2 ^ (depth + 1)),
    ∃ steps ≤ 3 + (depth + 1) * (5 * depth + 10),
      let a := (arithmeticStep natToRealKernel)^[steps] s
      a.pc = 17 ∧ a.halted = false ∧ a.rr 60 = (x : ℝ) ∧
      (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm) :=
  ⟨RateArithmetic.log2Kernel_correct, RateArithmetic.natToRealKernel_correct⟩
