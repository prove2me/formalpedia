-- Prove2me | solution 1 for SmaleNinth.lp_ram_zero_dimension_wrapper
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T09:37:29.68407+00:00
-- url     : https://prove2.me/submissions/285ad40e-d181-47a2-8642-2d8c1357b2e6

import Definitions.hex_f7.hex_cd.Def_SmaleNinth_BSSMachine
import Definitions.hex_40.hex_a1.Def_SmaleNinth_RealRAM
import Mathlib.Tactic.Ring

namespace SmaleNinth

private def wrapperPrefix : RAMProgram :=
  [.load 0 0, .jle 0 18, .pset 0 1, .load 1 0, .jle 1 9,
   .const 0 0, .const 1 0, .pset 0 0, .pjle 0 0 19,
   .pset 0 2, .const 2 1, .jle 0 18, .load 1 0, .jle 1 15, .reject,
   .sub 0 0 2, .pinc 0, .pjle 0 0 11, .accept]

def shiftRAMBranch (offset : ℕ) : RAMInstr → RAMInstr
  | .jle i dest => .jle i (offset + dest)
  | .pjle i j dest => .pjle i j (offset + dest)
  | other => other

def shiftRAMConfig (offset : ℕ) (s : RAMConfig) : RAMConfig :=
  { s with pc := offset + s.pc }

theorem ramStep_append_map (initialCode Q : RAMProgram) (s : RAMConfig) :
    RAMStep (initialCode ++ Q.map (shiftRAMBranch initialCode.length)) (shiftRAMConfig initialCode.length s) =
      shiftRAMConfig initialCode.length (RAMStep Q s) := by
  have hlook : (initialCode ++ Q.map (shiftRAMBranch initialCode.length))[initialCode.length + s.pc]? =
      Q[s.pc]?.map (shiftRAMBranch initialCode.length) := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _),
      show initialCode.length + s.pc - initialCode.length = s.pc by omega, List.getElem?_map]
  unfold RAMStep shiftRAMConfig
  rw [show (⟨initialCode.length + s.pc, s.regs, s.ptrs, s.mem⟩ : RAMConfig).pc =
      initialCode.length + s.pc from rfl, hlook]
  cases h : Q[s.pc]? with
  | none => rfl
  | some i => cases i <;> simp [shiftRAMBranch, Nat.add_assoc] <;> split <;> rfl

private def wrapperProgram (Q : RAMProgram) : RAMProgram :=
  wrapperPrefix ++ Q.map (shiftRAMBranch wrapperPrefix.length)

private theorem encodeDimensions {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    encodeLP A b 0 = (m : ℝ) ∧ encodeLP A b 1 = (n : ℝ) := by
  simp [encodeLP]

private theorem wrapperPositiveInit (Q : RAMProgram) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hm : 0 < m) (hn : 0 < n) :
    RAMRun (wrapperProgram Q) (encodeLP A b) 9 =
      shiftRAMConfig wrapperPrefix.length ⟨0, fun _ => 0, fun _ => 0, encodeLP A b⟩ := by
  have hm' : ¬ (m : ℝ) ≤ 0 := not_le_of_gt (Nat.cast_pos.mpr hm)
  have hn' : ¬ (n : ℝ) ≤ 0 := not_le_of_gt (Nat.cast_pos.mpr hn)
  simp only [RAMRun, Function.iterate_succ_apply, Function.iterate_zero_apply]
  simp [RAMStep, wrapperProgram, wrapperPrefix, (encodeDimensions A b).1,
    (encodeDimensions A b).2, hm', hn', shiftRAMConfig, Function.update_idem]
  funext i
  by_cases hi0 : i = 0
  · subst i
    simp
  by_cases hi1 : i = 1
  · subst i
    simp
  simp [Function.update_of_ne hi0, Function.update_of_ne hi1]

private theorem wrapperEmptyRows (Q : RAMProgram) {n : ℕ} (A : Matrix (Fin 0) (Fin n) ℝ)
    (b : Fin 0 → ℝ) : RAMHaltedWith (wrapperProgram Q) (RAMRun (wrapperProgram Q) (encodeLP A b) 2) true := by
  simp only [RAMRun, Function.iterate_succ_apply, Function.iterate_zero_apply]
  simp [RAMStep, RAMHaltedWith, wrapperProgram, wrapperPrefix, (encodeDimensions A b).1]

private theorem wrapperScanInit (Q : RAMProgram) {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℝ)
    (b : Fin m → ℝ) (hm : 0 < m) :
    let v := RAMRun (wrapperProgram Q) (encodeLP A b) 7
    v.pc = 11 ∧ v.regs 0 = (m : ℝ) ∧ v.regs 2 = 1 ∧ v.ptrs 0 = 2 ∧ v.mem = encodeLP A b := by
  have hm' : ¬ (m : ℝ) ≤ 0 := not_le_of_gt (Nat.cast_pos.mpr hm)
  simp only [RAMRun, Function.iterate_succ_apply, Function.iterate_zero_apply]
  simp [RAMStep, wrapperProgram, wrapperPrefix, (encodeDimensions A b).1, (encodeDimensions A b).2, hm']

private theorem wrapperRHS (m : ℕ) (A : Matrix (Fin m) (Fin 0) ℝ) (b : Fin m → ℝ) (i : Fin m) :
    encodeLP A b (2 + (i : ℤ)) = b i := by
  have hi : (i : ℤ) < (m : ℤ) := by exact_mod_cast i.isLt
  have hz : (2 : ℤ) + (i : ℤ) ≠ 0 := by omega
  have ho : (2 : ℤ) + (i : ℤ) ≠ 1 := by omega
  simp [encodeLP, hz, ho, hi]

private theorem wrapperScan (Q : RAMProgram) (a : ℕ) (base : ℤ) (u : RAMConfig)
    (hpc : u.pc = 11) (hcount : u.regs 0 = (a : ℝ)) (hone : u.regs 2 = 1)
    (hptr : u.ptrs 0 = base) :
    ∃ t ≤ 6 * a + 1, ∃ result : Bool,
      RAMHaltedWith (wrapperProgram Q) ((RAMStep (wrapperProgram Q))^[t] u) result ∧
      (result = true ↔ ∀ i : Fin a, u.mem (base + (i : ℤ)) ≤ 0) := by
  induction a generalizing base u with
  | zero =>
    refine ⟨1, by decide, true, ?_, ?_⟩
    · simp [RAMHaltedWith, RAMStep, wrapperProgram, wrapperPrefix, hpc, hcount]
    · simp
  | succ a ih =>
    have hpos : ¬ u.regs 0 ≤ 0 := by
      rw [hcount]
      exact not_le_of_gt (Nat.cast_pos.mpr (Nat.succ_pos a))
    by_cases hfirst : u.mem base ≤ 0
    · let v : RAMConfig :=
        ⟨11, Function.update (Function.update u.regs 1 (u.mem base)) 0 (a : ℝ),
         Function.update u.ptrs 0 (base + 1), u.mem⟩
      have hpos' : ¬ (a : ℝ) + 1 ≤ 0 :=
        not_le_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg a) zero_lt_one)
      have hiter : (RAMStep (wrapperProgram Q))^[6] u = v := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
        simp [RAMStep, wrapperProgram, wrapperPrefix, hpc, hcount, hpos', hone, hptr, hfirst, v]
      have haddr (j : Fin a) : base + (j.succ : ℤ) = base + 1 + (j : ℤ) := by
        simp only [Fin.val_succ, Int.natCast_succ]
        omega
      obtain ⟨r, hr, result, hhalt, hrest⟩ := ih (base + 1) v rfl
        (by simp [v]) (by simp [v, hone]) (by simp [v])
      refine ⟨r + 6, by omega, result, ?_, hrest.trans ?_⟩
      · rw [Function.iterate_add_apply, hiter]
        exact hhalt
      · constructor
        · intro h i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hfirst
          · rw [haddr]
            exact h j
        · intro h j
          change u.mem (base + 1 + (j : ℤ)) ≤ 0
          rw [← haddr]
          exact h j.succ
    · refine ⟨3, by omega, false, ?_, ?_⟩
      · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
        simp [RAMHaltedWith, RAMStep, wrapperProgram, wrapperPrefix, hpc, hpos, hptr, hfirst]
      · simp only [Bool.false_eq_true, false_iff]
        intro h
        exact hfirst (by simpa using h 0)

private theorem wrapperIterate (Q : RAMProgram) (t : ℕ) (s : RAMConfig) :
    (RAMStep (wrapperProgram Q))^[t] (shiftRAMConfig wrapperPrefix.length s) =
      shiftRAMConfig wrapperPrefix.length ((RAMStep Q)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact ramStep_append_map wrapperPrefix Q _

private theorem wrapperHalt (Q : RAMProgram) (s : RAMConfig) (b : Bool)
    (h : RAMHaltedWith Q s b) :
    RAMHaltedWith (wrapperProgram Q) (shiftRAMConfig wrapperPrefix.length s) b := by
  unfold RAMHaltedWith at h ⊢
  change (wrapperPrefix ++ Q.map (shiftRAMBranch wrapperPrefix.length))[wrapperPrefix.length + s.pc]? = _
  rw [List.getElem?_append_right (Nat.le_add_right _ _),
    show wrapperPrefix.length + s.pc - wrapperPrefix.length = s.pc by omega,
    List.getElem?_map, h]
  cases b <;> rfl

end SmaleNinth

open Matrix SmaleNinth

theorem solution (Q : SmaleNinth.RAMProgram) :
    ∃ (R : SmaleNinth.RAMProgram) (H : ℕ),
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        ((m = 0 ∨ n = 0) →
          ∃ result : Bool,
            SmaleNinth.RAMDecidesInTime R (SmaleNinth.encodeLP A b)
              (H * (m * n + m + 2)) result ∧
            (result = true ↔ m = 0 ∨ ∀ i, b i ≤ 0)) ∧
        (0 < m → 0 < n → ∀ (t : ℕ) (result : Bool),
          SmaleNinth.RAMDecidesInTime Q (SmaleNinth.encodeLP A b) t result →
          SmaleNinth.RAMDecidesInTime R (SmaleNinth.encodeLP A b)
            (t + H * (m * n + m + 2)) result) := by
  let R := wrapperProgram Q
  refine ⟨R, 8, fun m n A b => ⟨?_, ?_⟩⟩
  · intro hzero
    by_cases hm : m = 0
    · subst m
      exact ⟨true, ⟨2, by omega, wrapperEmptyRows Q A b⟩, by simp⟩
    have hn : n = 0 := hzero.resolve_left hm
    subst n
    let u := RAMRun R (encodeLP A b) 7
    have hinit : u.pc = 11 ∧ u.regs 0 = (m : ℝ) ∧ u.regs 2 = 1 ∧
        u.ptrs 0 = 2 ∧ u.mem = encodeLP A b := wrapperScanInit Q A b (Nat.pos_of_ne_zero hm)
    obtain ⟨hpc, hc, hone, hp, hmem⟩ := hinit
    obtain ⟨t, ht, result, hhalt, hresult⟩ := wrapperScan Q m 2 u hpc hc hone hp
    refine ⟨result, ⟨t + 7, by omega, ?_⟩, ?_⟩
    · simpa only [RAMRun, Function.iterate_add_apply, R, u] using hhalt
    · simpa only [hmem, wrapperRHS, hm, false_or] using hresult
  · intro hm hn t result hQ
    obtain ⟨steps, hsteps, hhalt⟩ := hQ
    refine ⟨steps + 9, by omega, ?_⟩
    have hinit := wrapperPositiveInit Q A b hm hn
    change RAMHaltedWith R (RAMRun R (encodeLP A b) (steps + 9)) result
    rw [RAMRun, Function.iterate_add_apply]
    change RAMHaltedWith R ((RAMStep R)^[steps] (RAMRun R (encodeLP A b) 9)) result
    rw [hinit, wrapperIterate]
    exact wrapperHalt Q _ result hhalt

