-- Prove2me | solution 1 for SimpleOmega94.speedup_ram_p3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:37:31.007664+00:00
-- url     : https://prove2.me/submissions/252599ae-4636-4cc5-89cb-3ad6012696e6

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.SpeedupRAMMid

/-! ## Section 1: Exact `Nat.rec` Execution Primitives & Flat-Block Micro-Gadgets -/

private def progAt (prog : RAMProgram) (pc₀ : ℕ) (sub : RAMProgram) : Prop :=
  ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]

private def evalCount (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram)
    (n : ℕ) (st : RAMState w) : ZMod p :=
  Nat.rec (motive := fun _ => RAMState w → ZMod p)
    (fun st => if st.halted && st.accepted then 1 else 0)
    (fun _ ih st =>
      if st.halted then (if st.accepted then 1 else 0)
      else
        match prog[st.pc]? with
        | some (.guessBit _) =>
          ih (ramStep prog st false).1 + ih (ramStep prog st true).1
        | _ =>
          ih (ramStep prog st false).1) n st

private def haltsWithin {w : ℕ} (prog : RAMProgram) (n : ℕ) (st : RAMState w) : Prop :=
  Nat.rec (motive := fun _ => RAMState w → Prop)
    (fun st => st.halted = true)
    (fun _ ih st => st.halted = true ∨ ∀ c : Bool, ih (ramStep prog st c).1) n st

private def DetExec {w : ℕ} (prog : RAMProgram) (k : ℕ) (s₁ s₂ : RAMState w) : Prop :=
  Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
    (fun s₁ s₂ => s₁ = s₂)
    (fun _ ih s₁ s₂ =>
      s₁.halted = false ∧
      (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
      ih (ramStep prog s₁ false).1 s₂) k s₁ s₂

private lemma progAt_split {prog p₁ p₂ : RAMProgram} {pc₀ : ℕ}
    (h : progAt prog pc₀ (p₁ ++ p₂)) :
    progAt prog pc₀ p₁ ∧ progAt prog (pc₀ + p₁.length) p₂ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := h i (by simp; omega)
    simpa [List.getElem_append_left hi] using h1
  · have h2 := h (p₁.length + i) (by simp; omega)
    have hidx : pc₀ + (p₁.length + i) = pc₀ + p₁.length + i := by omega
    rw [hidx, List.getElem_append_right (by omega)] at h2
    simpa [Nat.add_sub_cancel_left] using h2

private lemma progAt_getElem? {prog sub : RAMProgram} {pc₀ i : ℕ}
    (h : progAt prog pc₀ sub) (hi : i < sub.length) (x : RAMInstr) (hx : sub[i] = x) :
    prog[pc₀ + i]? = some x := by
  rw [h i hi, hx]

private lemma flatSubAt {prog blk : RAMProgram} {pc₀ off : ℕ}
    (hAt : progAt prog pc₀ blk) (sub : RAMProgram) (hle : off + sub.length ≤ blk.length)
    (heq : ∀ i (hi : i < sub.length), blk[off + i]'(by omega) = sub[i]) :
    progAt prog (pc₀ + off) sub := fun i hi => by
  have h1 := hAt (off + i) (by omega)
  rw [show pc₀ + (off + i) = pc₀ + off + i by omega] at h1
  rw [h1, heq i hi]

private lemma DetExec.refl {w : ℕ} {prog : RAMProgram} (st : RAMState w) :
    DetExec prog 0 st st := rfl

private lemma DetExec.single {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    (hh : st.halted = false) (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d)) :
    DetExec prog 1 st (ramStep prog st false).1 :=
  ⟨hh, hng, rfl⟩

private lemma DetExec.trans {w : ℕ} {prog : RAMProgram} {k₁ k₂ : ℕ} {s₀ s₁ s₂ : RAMState w}
    (h₁ : DetExec prog k₁ s₀ s₁) (h₂ : DetExec prog k₂ s₁ s₂) :
    DetExec prog (k₁ + k₂) s₀ s₂ := by
  induction k₁ generalizing s₀ with
  | zero =>
    change s₀ = s₁ at h₁; subst h₁; simpa using h₂
  | succ k ih =>
    obtain ⟨hh, hng, hrest⟩ := h₁
    rw [show k + 1 + k₂ = (k + k₂) + 1 by omega]
    exact ⟨hh, hng, ih hrest⟩

private lemma ramStep_nonGuess {w : ℕ} (prog : RAMProgram) (st : RAMState w)
    (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d)) (c : Bool) :
    ramStep prog st c = ((ramStep prog st false).1, false) := by
  by_cases hh : st.halted = true
  · simp [ramStep, hh]
  · simp only [ramStep, hh, Bool.false_eq_true, ite_false]
    cases hpc : prog[st.pc]? with
    | none => rfl
    | some instr =>
      cases instr with
      | guessBit d => exact absurd hpc (hng d)
      | _ => rfl

private lemma haltsWithin_succ {w : ℕ} (prog : RAMProgram) (n : ℕ) (st : RAMState w) :
    haltsWithin prog (n + 1) st = (st.halted = true ∨ ∀ c : Bool, haltsWithin prog n (ramStep prog st c).1) := rfl

private lemma evalCount_succ (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram) (n : ℕ) (st : RAMState w) :
    evalCount p prog (n + 1) st =
      if st.halted then (if st.accepted then 1 else 0)
      else match prog[st.pc]? with
        | some (.guessBit _) => evalCount p prog n (ramStep prog st false).1 + evalCount p prog n (ramStep prog st true).1
        | _ => evalCount p prog n (ramStep prog st false).1 := rfl

private lemma haltsWithin_halted {w : ℕ} (prog : RAMProgram) (st : RAMState w)
    (hh : st.halted = true) : ∀ n, haltsWithin prog n st
  | 0 => hh
  | _ + 1 => Or.inl hh

private lemma haltsWithin_mono {w : ℕ} (prog : RAMProgram) :
    ∀ {n₁ n₂ : ℕ} {st : RAMState w}, n₁ ≤ n₂ → haltsWithin prog n₁ st → haltsWithin prog n₂ st
  | 0, n₂, st, _, h => haltsWithin_halted prog st h n₂
  | n₁ + 1, n₂, st, hle, h => by
    cases n₂ with
    | zero => omega
    | succ m =>
      rcases h with hh | hs
      · exact Or.inl hh
      · exact Or.inr fun c => haltsWithin_mono prog (by omega) (hs c)

private lemma evalCount_halted (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram)
    (st : RAMState w) (hh : st.halted = true) :
    ∀ n, evalCount p prog n st = if st.accepted then 1 else 0
  | 0 => by simp [evalCount, hh]
  | n + 1 => by simp [evalCount, hh]

private lemma evalCount_eq_of_haltsWithin (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram) :
    ∀ {n₁ n₂ : ℕ} {st : RAMState w},
      haltsWithin prog n₁ st → n₁ ≤ n₂ → evalCount p prog n₂ st = evalCount p prog n₁ st
  | 0, n₂, st, hh, _ => by
    rw [evalCount_halted p prog st hh n₂, evalCount_halted p prog st hh 0]
  | n₁ + 1, n₂, st, h, hle => by
    cases n₂ with
    | zero => omega
    | succ m =>
      rcases h with hh | hs
      · rw [evalCount_halted p prog st hh (m + 1), evalCount_halted p prog st hh (n₁ + 1)]
      · by_cases hh : st.halted = true
        · rw [evalCount_halted p prog st hh (m + 1), evalCount_halted p prog st hh (n₁ + 1)]
        · have hhF : st.halted = false := Bool.eq_false_iff.mpr hh
          change (if st.halted then (if st.accepted then 1 else 0) else match prog[st.pc]? with
            | some (.guessBit _) => evalCount p prog m (ramStep prog st false).1 + evalCount p prog m (ramStep prog st true).1
            | _ => evalCount p prog m (ramStep prog st false).1) =
            (if st.halted then (if st.accepted then 1 else 0) else match prog[st.pc]? with
            | some (.guessBit _) => evalCount p prog n₁ (ramStep prog st false).1 + evalCount p prog n₁ (ramStep prog st true).1
            | _ => evalCount p prog n₁ (ramStep prog st false).1)
          simp only [hhF, Bool.false_eq_true, ite_false]
          cases prog[st.pc]? with
          | none => exact evalCount_eq_of_haltsWithin p prog (hs false) (by omega)
          | some instr =>
            cases instr with
            | guessBit _ =>
              rw [evalCount_eq_of_haltsWithin p prog (hs false) (by omega),
                  evalCount_eq_of_haltsWithin p prog (hs true) (by omega)]
            | _ => exact evalCount_eq_of_haltsWithin p prog (hs false) (by omega)

private lemma DetExec.haltsWithin {w : ℕ} {prog : RAMProgram} {k : ℕ} {s₀ s₁ : RAMState w}
    (h : DetExec prog k s₀ s₁) {fuel : ℕ} (hf : k ≤ fuel)
    (h1 : haltsWithin prog (fuel - k) s₁) : haltsWithin prog fuel s₀ := by
  induction k generalizing s₀ fuel with
  | zero =>
    change s₀ = s₁ at h; subst h; simpa using h1
  | succ k ih =>
    obtain ⟨_, hng, hrest⟩ := h
    cases fuel with
    | zero => omega
    | succ f =>
      rw [haltsWithin_succ]
      refine Or.inr fun c => ?_
      rw [congrArg Prod.fst (ramStep_nonGuess prog s₀ hng c)]
      exact ih hrest (by omega) (by simpa [Nat.succ_sub_succ] using h1)

private lemma DetExec.evalCount_eq (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} {prog : RAMProgram}
    {k : ℕ} {s₀ s₁ : RAMState w}
    (h : DetExec prog k s₀ s₁) {fuel : ℕ} (hf : k ≤ fuel) :
    evalCount p prog fuel s₀ = evalCount p prog (fuel - k) s₁ := by
  induction k generalizing s₀ fuel with
  | zero =>
    change s₀ = s₁ at h; subst h; simp
  | succ k ih =>
    obtain ⟨hh, hng, hrest⟩ := h
    cases fuel with
    | zero => omega
    | succ f =>
      rw [evalCount_succ]
      simp only [hh, Bool.false_eq_true, ite_false]
      cases hpc : prog[s₀.pc]? with
      | none =>
        rw [ih hrest (by omega), Nat.succ_sub_succ]
      | some instr =>
        cases instr with
        | guessBit d => exact absurd hpc (hng d)
        | _ => rw [ih hrest (by omega), Nat.succ_sub_succ]

private lemma haltsWithin_guessStep {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.guessBit d)) {f : ℕ} (hf : 1 ≤ f)
    (h0 : haltsWithin prog (f - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d 0 })
    (h1 : haltsWithin prog (f - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w 1) }) :
    haltsWithin prog f st := by
  cases f with
  | zero => omega
  | succ m =>
    rw [haltsWithin_succ]
    refine Or.inr fun c => ?_
    cases c
    · simpa [ramStep, hh, hpc] using h0
    · simpa [ramStep, hh, hpc] using h1

private lemma evalCount_guessStep (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} {prog : RAMProgram}
    {st : RAMState w} {d : Fin 8}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.guessBit d)) {f : ℕ} (hf : 1 ≤ f) :
    evalCount p prog f st =
      evalCount p prog (f - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d 0 } +
      evalCount p prog (f - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w 1) } := by
  cases f with
  | zero => omega
  | succ m =>
    rw [evalCount_succ]
    simp only [hh, hpc, Bool.false_eq_true, ite_false, Nat.add_sub_cancel, ramStep]
    rfl

/-! ### `BitVec` Arithmetic & Straight-Line Executor -/

private lemma bv_toNat_ofNat_lt {w a : ℕ} (ha : a < 2 ^ w) :
    (BitVec.ofNat w a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private lemma bv_ofNat_add {w a b : ℕ} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private lemma bv_ofNat_sub {w a b : ℕ} (hba : b ≤ a) (ha : a < 2 ^ w) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_toNat_ofNat_lt ha, bv_toNat_ofNat_lt (by omega),
      bv_toNat_ofNat_lt (by omega)]
  have : 2 ^ w - b + a = 2 ^ w + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma bv_ofNat_shl {w a s : ℕ} (hs : s < 2 ^ w) (ha : a < 2 ^ w) (hprod : a * 2 ^ s < 2 ^ w) :
    BitVec.ofNat w a <<< (BitVec.ofNat w s).toNat = BitVec.ofNat w (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_toNat_ofNat_lt hs, bv_toNat_ofNat_lt ha,
      bv_toNat_ofNat_lt hprod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hprod]

private def isPlainInstr : RAMInstr → Bool
  | .loadImm _ _ | .loadMem _ _ | .storeMem _ _
  | .add _ _ _ | .sub _ _ _ | .xor _ _ _ | .shl _ _ _ | .shr _ _ _ => true
  | _ => false

private def stepPlain {w : ℕ} (instr : RAMInstr) (st : RAMState w) : RAMState w :=
  match instr with
  | .loadImm d v => { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w v) }
  | .loadMem d a => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) }
  | .storeMem a s => { st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a).toNat (st.regs s) }
  | .add d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) }
  | .sub d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) }
  | .xor d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a ^^^ st.regs b) }
  | .shl d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a <<< (st.regs b).toNat) }
  | .shr d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a >>> (st.regs b).toNat) }
  | _ => st

private def execPlain {w : ℕ} (L : RAMProgram) (st : RAMState w) : RAMState w :=
  L.foldl (fun s i => stepPlain i s) st

private lemma detExec_plain_one {w : ℕ} {prog : RAMProgram} {st : RAMState w} {instr : RAMInstr}
    (hh : st.halted = false) (hg : prog[st.pc]? = some instr) (hp : isPlainInstr instr = true) :
    DetExec prog 1 st (stepPlain instr st) := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by
    rw [hg] at h; cases h; simp [isPlainInstr] at hp
  have hstep : (ramStep prog st false).1 = stepPlain instr st := by
    cases instr <;> simp [isPlainInstr] at hp <;> simp [ramStep, hh, hg, stepPlain]
  rw [← hstep]; exact DetExec.single hh hng

private lemma detExec_plainSeq {w : ℕ} {prog : RAMProgram} {base : ℕ} (L : RAMProgram)
    (hAt : progAt prog base L) (hplain : ∀ i ∈ L, isPlainInstr i = true)
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false) :
    DetExec prog L.length st (execPlain L st) := by
  induction L generalizing base st with
  | nil => exact DetExec.refl st
  | cons a rest ih =>
    have haP : isPlainInstr a = true := hplain a (by simp)
    have hrestP : ∀ i ∈ rest, isPlainInstr i = true := fun i hi => hplain i (by simp [hi])
    have hg0 : prog[st.pc]? = some a := by
      have h0 := hAt 0 (by simp)
      simp only [add_zero, List.getElem_cons_zero] at h0
      rwa [hpc]
    have h1 := detExec_plain_one hh hg0 haP
    have hpc1 : (stepPlain a st).pc = base + 1 := by
      cases a <;> simp [isPlainInstr] at haP <;> simp [stepPlain, hpc]
    have hh1 : (stepPlain a st).halted = false := by
      cases a <;> simp [isPlainInstr] at haP <;> simp [stepPlain, hh]
    have hAtRest : progAt prog (base + 1) rest := fun i hi => by
      have h := hAt (i + 1) (by simp; omega)
      simpa [add_assoc, Nat.add_comm 1 i] using h
    have hrest := ih hAtRest hrestP (stepPlain a st) hpc1 hh1
    simpa [execPlain, List.length_cons, Nat.add_comm 1 rest.length] using h1.trans hrest

private lemma detExec_branchLt_true {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    {a b : Fin 8} {tgt : ℕ} (hh : st.halted = false)
    (hg : prog[st.pc]? = some (.branchLt a b tgt)) (hlt : (st.regs a).toNat < (st.regs b).toNat) :
    DetExec prog 1 st { st with pc := tgt } := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by rw [hg] at h; cases h
  have hstep : (ramStep prog st false).1 = { st with pc := tgt } := by simp [ramStep, hh, hg, hlt]
  rw [← hstep]; exact DetExec.single hh hng

private lemma detExec_branchLt_false {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    {a b : Fin 8} {tgt : ℕ} (hh : st.halted = false)
    (hg : prog[st.pc]? = some (.branchLt a b tgt)) (hge : ¬ (st.regs a).toNat < (st.regs b).toNat) :
    DetExec prog 1 st { st with pc := st.pc + 1 } := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by rw [hg] at h; cases h
  have hstep : (ramStep prog st false).1 = { st with pc := st.pc + 1 } := by simp [ramStep, hh, hg, hge]
  rw [← hstep]; exact DetExec.single hh hng

/-! ### Micro-Gadgets (`loadVar`, `storeVar`, `loadTape`, `jmp`) -/

private def loadVar (dst : Fin 8) (idx : ℕ) : RAMProgram :=
  [.loadImm 6 idx, .add 6 7 6, .loadMem dst 6]

private def storeVar (idx : ℕ) (src : Fin 8) : RAMProgram :=
  [.loadImm 6 idx, .add 6 7 6, .storeMem 6 src]

private def loadTape (dst : Fin 8) (idx : ℕ) : RAMProgram :=
  [.loadMem 6 7, .loadImm dst idx, .add 6 6 dst, .loadMem dst 6]

private def jmp (target : ℕ) : RAMProgram :=
  [.loadImm 5 0, .loadImm 6 1, .branchLt 5 6 target]

private lemma detExec_loadVar {w : ℕ} {prog : RAMProgram} {base idx SBase : ℕ} {dst : Fin 8}
    (_hd6 : dst ≠ 6) (_hd7 : dst ≠ 7)
    (hAt : progAt prog base (loadVar dst idx))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hsum : SBase + idx < 2 ^ w) :
    DetExec prog 3 st
      { st with
        pc := base + 3
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + idx)))
          dst (st.mem (SBase + idx)) } := by
  have hd := detExec_plainSeq (loadVar dst idx) hAt
    (by intro i hi; simp [loadVar] at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (loadVar dst idx) st =
      { st with
        pc := base + 3
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + idx)))
          dst (st.mem (SBase + idx)) } := by
    simp only [execPlain, loadVar, List.foldl_cons, List.foldl_nil, stepPlain, hpc,
      Function.update_self, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6), hr7,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum, Function.update_idem]
  rwa [heq] at hd

private lemma detExec_storeVar {w : ℕ} {prog : RAMProgram} {base idx SBase : ℕ} {src : Fin 8}
    (hs6 : src ≠ 6)
    (hAt : progAt prog base (storeVar idx src))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hsum : SBase + idx < 2 ^ w) :
    DetExec prog 3 st
      { st with
        pc := base + 3
        regs := Function.update st.regs 6 (BitVec.ofNat w (SBase + idx))
        mem := Function.update st.mem (SBase + idx) (st.regs src) } := by
  have hd := detExec_plainSeq (storeVar idx src) hAt
    (by intro i hi; simp [storeVar] at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (storeVar idx src) st =
      { st with
        pc := base + 3
        regs := Function.update st.regs 6 (BitVec.ofNat w (SBase + idx))
        mem := Function.update st.mem (SBase + idx) (st.regs src) } := by
    simp only [execPlain, storeVar, List.foldl_cons, List.foldl_nil, stepPlain, hpc,
      Function.update_self, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6), hr7,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum, Function.update_idem, Function.update_of_ne hs6]
  rwa [heq] at hd

private lemma detExec_loadTape {w : ℕ} {prog : RAMProgram} {base idx SBase memBound : ℕ} {dst : Fin 8}
    (hd6 : dst ≠ 6) (_hd7 : dst ≠ 7)
    (hAt : progAt prog base (loadTape dst idx))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hSBase : SBase < 2 ^ w)
    (hm0 : st.mem SBase = BitVec.ofNat w memBound) (hsum : memBound + idx < 2 ^ w) :
    DetExec prog 4 st
      { st with
        pc := base + 4
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx)))
          dst (st.mem (memBound + idx)) } := by
  have hd := detExec_plainSeq (loadTape dst idx) hAt
    (by intro i hi; simp [loadTape] at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl) st hpc hh
  have heq : execPlain (loadTape dst idx) st =
      { st with
        pc := base + 4
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx)))
          dst (st.mem (memBound + idx)) } := by
    simp only [execPlain, loadTape, List.foldl_cons, List.foldl_nil, stepPlain, hpc, hr7,
      bv_toNat_ofNat_lt hSBase, hm0, Function.update_self, Function.update_of_ne hd6.symm,
      bv_ofNat_add, bv_toNat_ofNat_lt hsum]
    have hreg : Function.update (Function.update (Function.update (Function.update st.regs 6 (BitVec.ofNat w memBound))
        dst (BitVec.ofNat w idx)) 6 (BitVec.ofNat w (memBound + idx))) dst (st.mem (memBound + idx)) =
        Function.update (Function.update st.regs 6 (BitVec.ofNat w (memBound + idx))) dst (st.mem (memBound + idx)) := by
      funext r
      by_cases hrd : r = dst
      · subst hrd; simp
      · by_cases hr6 : r = 6
        · subst hr6; simp [hd6.symm]
        · simp [hrd, hr6]
    rw [hreg]
  rwa [heq] at hd

private lemma detExec_jmp {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram} {base target : ℕ}
    (hAt : progAt prog base (jmp target))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false) :
    DetExec prog 3 st
      { st with
        pc := target
        regs := Function.update (Function.update st.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } := by
  have h1 := detExec_plainSeq [.loadImm 5 0, .loadImm 6 1]
    (progAt_split (p₁ := [.loadImm 5 0, .loadImm 6 1]) (p₂ := [.branchLt 5 6 target]) hAt).1
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl) st hpc hh
  let st1 := execPlain [.loadImm 5 0, .loadImm 6 1] st
  have h0 : (st1.regs 5).toNat = 0 := by simp [st1, execPlain, stepPlain]
  have h1n : (st1.regs 6).toNat = 1 := by
    simp only [st1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, Function.update_self]
    exact bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hg2 : prog[st1.pc]? = some (.branchLt 5 6 target) := by
    have hpc1 : st1.pc = base + 2 := by simp [st1, execPlain, stepPlain, hpc]
    rw [hpc1]; exact progAt_getElem? hAt (by simp [jmp]) (.branchLt 5 6 target) rfl
  have h2 := detExec_branchLt_true (st := st1) (by simp [st1, execPlain, stepPlain, hh]) hg2 (by omega)
  have hres := h1.trans h2
  have hst1eq : { st1 with pc := target } =
      { st with pc := target, regs := Function.update (Function.update st.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } := by
    cases st; simp [st1, execPlain, stepPlain]
  rwa [hst1eq] at hres

/-! ## Section 2: Phase 3 — Recover Scratchpad, Read `(H3)` Pointers, Guess Packed `ζ`, Zero `batchBuf` -/

private def phase3a1Tail : RAMProgram :=
  [ .loadMem 1 0, .loadImm 2 16, .add 2 1 2, .loadMem 7 2, .storeMem 7 1,
    .loadImm 0 0, .loadMem 2 0, .loadMem 0 2,
    .loadImm 6 1, .add 6 7 6, .storeMem 6 0,
    .loadImm 3 1, .add 2 2 3, .loadMem 0 2,
    .loadImm 6 2, .add 6 7 6, .storeMem 6 0,
    .loadImm 3 3, .add 2 2 3, .loadMem 0 2,
    .loadImm 6 3, .add 6 7 6, .storeMem 6 0,
    .loadImm 3 1, .add 2 2 3, .loadMem 0 2 ]

private def phase3a2Prog : RAMProgram :=
  [ .loadImm 6 4, .add 6 7 6, .storeMem 6 0,
    .loadImm 6 2, .add 6 7 6, .loadMem 0 6,
    .loadImm 1 32, .add 0 0 1, .add 0 7 0,
    .loadImm 6 5, .add 6 7 6, .storeMem 6 0,
    .loadImm 0 0,
    .loadImm 6 16, .add 6 7 6, .storeMem 6 0,
    .loadImm 6 18, .add 6 7 6, .storeMem 6 0 ]

private def phase3bHeadProg (pc3b pc3c : ℕ) : RAMProgram :=
  [ .loadImm 6 16, .add 6 7 6, .loadMem 0 6,
    .loadImm 6 2, .add 6 7 6, .loadMem 1 6,
    .branchLt 0 1 (pc3b + 10),
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 pc3c,
    .loadImm 6 18, .add 6 7 6, .loadMem 1 6,
    .loadImm 2 32, .add 2 7 2, .add 2 2 0, .storeMem 2 1,
    .loadImm 6 3, .add 6 7 6, .loadMem 2 6,
    .add 2 2 0, .loadMem 1 2 ]

private def phase3bWord1Prog (pcW : ℕ) : RAMProgram :=
  [ .loadImm 5 0,
    .branchLt 5 1 (pcW + 5),
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 (pcW + 51),
    .loadMem 6 7, .loadImm 2 7, .add 6 6 2, .loadMem 2 6,
    .branchLt 1 2 (pcW + 14),
    .add 3 2 5,
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 (pcW + 15),
    .add 3 1 5,
    .sub 1 1 3,
    .loadImm 0 0, .loadImm 4 1, .loadImm 5 0, .loadImm 6 1,
    .branchLt 5 3 (pcW + 22),
    .branchLt 5 6 (pcW + 29),
    .guessBit 2,
    .branchLt 5 2 (pcW + 25),
    .branchLt 5 6 (pcW + 26),
    .add 0 0 4,
    .add 4 4 4,
    .sub 3 3 6,
    .branchLt 5 6 (pcW + 20) ]

private def phase3bWord2Prog (pc3b pcW : ℕ) : RAMProgram :=
  [ .loadImm 6 20, .add 6 7 6, .storeMem 6 1,
    .loadImm 6 5, .add 6 7 6, .loadMem 2 6,
    .loadImm 6 18, .add 6 7 6, .loadMem 3 6,
    .add 2 2 3, .storeMem 2 0,
    .loadImm 4 1, .add 3 3 4,
    .loadImm 6 18, .add 6 7 6, .storeMem 6 3,
    .loadImm 6 20, .add 6 7 6, .loadMem 1 6,
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 pcW,
    .loadImm 6 16, .add 6 7 6, .loadMem 0 6,
    .loadImm 1 1, .add 0 0 1,
    .loadImm 6 16, .add 6 7 6, .storeMem 6 0,
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 pc3b ]

private def phase3c1Prog : RAMProgram :=
  [ .loadImm 6 5, .add 6 7 6, .loadMem 0 6,
    .loadImm 6 18, .add 6 7 6, .loadMem 1 6,
    .add 0 0 1,
    .loadImm 6 6, .add 6 7 6, .storeMem 6 0,
    .loadMem 6 7, .loadImm 1 17, .add 6 6 1, .loadMem 1 6,
    .add 2 0 1,
    .loadImm 6 7, .add 6 7 6, .storeMem 6 2 ]

private def phase3c2Prog : RAMProgram :=
  [ .loadImm 0 1,
    .loadImm 6 8, .add 6 7 6, .storeMem 6 0,
    .loadImm 0 0,
    .loadImm 6 9, .add 6 7 6, .storeMem 6 0,
    .loadImm 6 10, .add 6 7 6, .storeMem 6 0,
    .loadImm 6 13, .add 6 7 6, .storeMem 6 0,
    .loadImm 6 6, .add 6 7 6, .loadMem 0 6,
    .loadImm 6 11, .add 6 7 6, .storeMem 6 0,
    .loadImm 6 12, .add 6 7 6, .storeMem 6 0 ]

private def phase3Prog (findAnchorProg zeroLoopProg : ℕ → RAMProgram) (pc3 : ℕ) : RAMProgram :=
  findAnchorProg pc3 ++
  (phase3a1Tail ++
  (phase3a2Prog ++
  (phase3bHeadProg (pc3 + 53) (pc3 + 137) ++
  (phase3bWord1Prog (pc3 + 75) ++
  (phase3bWord2Prog (pc3 + 53) (pc3 + 75) ++
  (phase3c1Prog ++
  (zeroLoopProg (pc3 + 155) ++ phase3c2Prog)))))))

private lemma phase3Prog_length (findAnchorProg zeroLoopProg : ℕ → RAMProgram)
    (hFA : ∀ pc, (findAnchorProg pc).length = 8)
    (hZL : ∀ pc, (zeroLoopProg pc).length = 8) (pc3 : ℕ) :
    (phase3Prog findAnchorProg zeroLoopProg pc3).length = 186 := by
  simp only [phase3Prog, List.length_append, hFA, hZL, phase3a1Tail, phase3a2Prog,
    phase3bHeadProg, phase3bWord1Prog, phase3bWord2Prog, phase3c1Prog, phase3c2Prog,
    List.length_cons, List.length_nil]

private lemma phase3_split {findAnchorProg zeroLoopProg : ℕ → RAMProgram}
    (hFA : ∀ pc, (findAnchorProg pc).length = 8)
    (hZL : ∀ pc, (zeroLoopProg pc).length = 8)
    {prog : RAMProgram} {pc3 : ℕ}
    (hAt : progAt prog pc3 (phase3Prog findAnchorProg zeroLoopProg pc3)) :
    progAt prog pc3 (findAnchorProg pc3) ∧
    progAt prog (pc3 + 8) phase3a1Tail ∧
    progAt prog (pc3 + 34) phase3a2Prog ∧
    progAt prog (pc3 + 53) (phase3bHeadProg (pc3 + 53) (pc3 + 137)) ∧
    progAt prog (pc3 + 75) (phase3bWord1Prog (pc3 + 75)) ∧
    progAt prog (pc3 + 104) (phase3bWord2Prog (pc3 + 53) (pc3 + 75)) ∧
    progAt prog (pc3 + 137) phase3c1Prog ∧
    progAt prog (pc3 + 155) (zeroLoopProg (pc3 + 155)) ∧
    progAt prog (pc3 + 163) phase3c2Prog := by
  have h1 := progAt_split hAt
  have h2 := progAt_split (by rw [hFA] at h1; exact h1.2)
  have h3 := progAt_split (by simpa [phase3a1Tail, add_assoc] using h2.2)
  have h4 := progAt_split (by simpa [phase3a2Prog, add_assoc] using h3.2)
  have h5 := progAt_split (by simpa [phase3bHeadProg, add_assoc] using h4.2)
  have h6 := progAt_split (by simpa [phase3bWord1Prog, add_assoc] using h5.2)
  have h7 := progAt_split (by simpa [phase3bWord2Prog, add_assoc] using h6.2)
  have h8 := progAt_split (by simpa [phase3c1Prog, add_assoc] using h7.2)
  have h9 : progAt prog (pc3 + 163) phase3c2Prog := by
    have := h8.2; rw [hZL, show pc3 + 155 + 8 = pc3 + 163 by omega] at this; exact this
  exact ⟨h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9⟩

/-! ### Phase 3 Helper Lemmas: `ζ` Packing Arithmetic & Sub-Block Specs -/

private lemma numWords_le_width (aw w : ℕ) (hw : 1 ≤ w) : (aw + w - 1) / w ≤ aw := by
  have h1 : aw * 1 ≤ aw * w := Nat.mul_le_mul_left aw hw
  have hlt : aw + w - 1 < (aw + 1) * w := by rw [Nat.succ_mul]; omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt))

private lemma numWords_succ_step (rem w : ℕ) (hw : 1 ≤ w) (hpos : 0 < rem) :
    (rem + w - 1) / w = 1 + (rem - min w rem + w - 1) / w := by
  by_cases hlt : rem < w
  · have hmin : min w rem = rem := Nat.min_eq_right (by omega)
    rw [hmin, Nat.sub_self, zero_add]
    have h1 : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (rem + w - 1) / w = 1 := by
      have hge : 1 ≤ (rem + w - 1) / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hlt2 : (rem + w - 1) / w < 2 := Nat.div_lt_of_lt_mul (by omega : rem + w - 1 < w * 2)
      omega
    omega
  · have hmin : min w rem = w := Nat.min_eq_left (by omega)
    rw [hmin]
    have hEq : rem + w - 1 = (rem - w + w - 1) + w := by omega
    rw [hEq, Nat.add_div_right _ (by omega), Nat.add_comm]

/-- Packed `w`-bit word of `bits : Fin subLen → Bool` (`subLen ≤ w`). -/
private def packSubWord {w subLen : ℕ} (bits : Fin subLen → Bool) : BitVec w :=
  BitVec.ofNat w (∑ k : Fin subLen, if bits k then 2 ^ k.1 else 0)

/-- Number of `w`-bit words needed for outer bundle `b`. -/
private def outerNumWords (w : ℕ) {nO : ℕ} (outerW : Fin nO → ℕ) (b : Fin nO) : ℕ :=
  (outerW b + w - 1) / w

/-- Starting word offset in `ζBuf` for outer bundle `b`. -/
private def outerWordOff (w : ℕ) {nO : ℕ} (outerW : Fin nO → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin nO, if i.1 < k then outerNumWords w outerW i else 0

private lemma outerWordOff_zero (w : ℕ) {nO : ℕ} (outerW : Fin nO → ℕ) :
    outerWordOff w outerW 0 = 0 := by
  simp [outerWordOff]

private lemma outerWordOff_succ (w : ℕ) {nO : ℕ} (outerW : Fin nO → ℕ) (k : ℕ) (hk : k < nO) :
    outerWordOff w outerW (k + 1) = outerWordOff w outerW k + outerNumWords w outerW ⟨k, hk⟩ := by
  unfold outerWordOff
  have hsplit : ∀ i : Fin nO,
      (if i.1 < k + 1 then outerNumWords w outerW i else 0) =
      (if i.1 < k then outerNumWords w outerW i else 0) +
      (if i = ⟨k, hk⟩ then outerNumWords w outerW i else 0) := fun i => by
    by_cases h1 : i.1 < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      simp [h1, show i.1 < k + 1 by omega, hne]
    · by_cases h2 : i.1 = k
      · have heq : i = ⟨k, hk⟩ := Fin.ext h2
        simp [h1, heq, show i.1 < k + 1 by omega]
      · have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp [h1, hne, show ¬ (i.1 < k + 1) by omega]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma outerWordOff_le_sum (w : ℕ) (hw : 1 ≤ w) {nO : ℕ} (outerW : Fin nO → ℕ) (k : ℕ) :
    outerWordOff w outerW k ≤ ∑ i : Fin nO, outerW i := by
  unfold outerWordOff
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact numWords_le_width (outerW i) w hw
  · exact Nat.zero_le _

private def finBoolSuccEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p i := Fin.cases p.1 p.2 i
  left_inv f := funext fun i => by cases i using Fin.cases <;> rfl
  right_inv p := Prod.ext rfl (funext fun _ => rfl)

/-- Phase 3b bit loop (`pcW + 20 .. pcW + 28`): guesses `subLen` bits LSB-first into `r0`. -/
private lemma phase3b_bitLoop (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pcW : ℕ} (hAt : progAt prog pcW (phase3bWord1Prog pcW))
    (subLen : ℕ) (hsub : subLen ≤ w)
    (st : RAMState w) (hh : st.halted = false)
    (r1Val r7Val : BitVec w)
    (remFuel : ℕ) (val : (Fin subLen → Bool) → ZMod p)
    (hCont : ∀ (bits : Fin subLen → Bool) (regs : Fin 8 → BitVec w),
      regs 0 = packSubWord bits → regs 1 = r1Val → regs 7 = r7Val →
      let stC : RAMState w := { st with pc := pcW + 29, regs := regs }
      haltsWithin prog remFuel stC ∧ evalCount p prog remFuel stC = val bits)
    (regs0 : Fin 8 → BitVec w)
    (hr0 : regs0 0 = BitVec.ofNat w 0) (hr1 : regs0 1 = r1Val)
    (hr3 : regs0 3 = BitVec.ofNat w subLen) (hr4 : regs0 4 = BitVec.ofNat w 1)
    (hr5 : regs0 5 = BitVec.ofNat w 0) (hr6 : regs0 6 = BitVec.ofNat w 1) (hr7 : regs0 7 = r7Val)
    (fuel : ℕ) (hfuel : 8 * subLen + 2 + remFuel ≤ fuel) :
    haltsWithin prog fuel { st with pc := pcW + 20, regs := regs0 } ∧
    evalCount p prog fuel { st with pc := pcW + 20, regs := regs0 } =
      ∑ bits : Fin subLen → Bool, val bits := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hg20 : prog[pcW + 20]? = some (.branchLt 5 3 (pcW + 22)) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hg21 : prog[pcW + 21]? = some (.branchLt 5 6 (pcW + 29)) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hg22 : prog[pcW + 22]? = some (.guessBit 2) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hg23 : prog[pcW + 23]? = some (.branchLt 5 2 (pcW + 25)) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hg24 : prog[pcW + 24]? = some (.branchLt 5 6 (pcW + 26)) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hg25 : prog[pcW + 25]? = some (.add 0 0 4) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hg26 : prog[pcW + 26]? = some (.add 4 4 4) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hg27 : prog[pcW + 27]? = some (.sub 3 3 6) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hg28 : prog[pcW + 28]? = some (.branchLt 5 6 (pcW + 20)) := progAt_getElem? hAt (by simp [phase3bWord1Prog]) _ rfl
  have hloop : ∀ (rem idx : ℕ) (hidx : idx + rem = subLen) (pref : Fin idx → Bool)
      (regs : Fin 8 → BitVec w),
      regs 0 = BitVec.ofNat w (∑ k : Fin idx, if pref k then 2 ^ k.1 else 0) →
      regs 1 = r1Val → regs 3 = BitVec.ofNat w rem → regs 4 = BitVec.ofNat w (2 ^ idx) →
      regs 5 = BitVec.ofNat w 0 → regs 6 = BitVec.ofNat w 1 → regs 7 = r7Val →
      ∀ f, 8 * rem + 2 + remFuel ≤ f →
        let stL : RAMState w := { st with pc := pcW + 20, regs := regs }
        haltsWithin prog f stL ∧
        evalCount p prog f stL =
          ∑ suf : Fin rem → Bool, val fun j =>
            if h : j.1 < idx then pref ⟨j.1, h⟩ else suf ⟨j.1 - idx, by omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro idx hidx pref regs hr0' hr1' hr3' _ hr5' hr6' hr7' f hf
      have hidxE : idx = subLen := by omega
      let s0 : RAMState w := { st with pc := pcW + 20, regs := regs }
      have d1 : DetExec prog 1 s0 { s0 with pc := pcW + 21 } := by
        have hge : ¬ (s0.regs 5).toNat < (s0.regs 3).toNat := by simp [s0, hr5', hr3', h0nat]
        simpa [s0, add_assoc] using detExec_branchLt_false (st := s0) hh (by simpa [s0] using hg20) hge
      have d2 : DetExec prog 1 { s0 with pc := pcW + 21 } { st with pc := pcW + 29, regs := regs } := by
        have hlt : (s0.regs 5).toNat < (s0.regs 6).toNat := by simp [s0, hr5', hr6', h0nat, h1nat]
        simpa [s0] using detExec_branchLt_true (st := { s0 with pc := pcW + 21 }) hh (by simpa [s0] using hg21) hlt
      let bits : Fin subLen → Bool := fun j => pref ⟨j.1, by omega⟩
      have hr0Fin : regs 0 = packSubWord bits := by
        rw [hr0']; unfold packSubWord; congr 1
        refine Fintype.sum_equiv (finCongr hidxE) _ _ fun k => by simp [bits]
      obtain ⟨hhC, hevC⟩ := hCont bits regs hr0Fin hr1' hr7'
      have d2' := d1.trans d2
      refine ⟨d2'.haltsWithin (by omega) (haltsWithin_mono prog (by omega) hhC), ?_⟩
      rw [d2'.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p prog hhC (by omega), hevC]
      rw [Finset.univ_unique, Finset.sum_singleton]
      congr 1; funext j; simp [bits, show j.1 < idx by omega]
    | succ rem ih =>
      intro idx hidx pref regs hr0' hr1' hr3' hr4' hr5' hr6' hr7' f hf
      let s0 : RAMState w := { st with pc := pcW + 20, regs := regs }
      have hrem_lt : rem + 1 < 2 ^ w := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      have d1 : DetExec prog 1 s0 { s0 with pc := pcW + 22 } := by
        have hlt : (s0.regs 5).toNat < (s0.regs 3).toNat := by
          rw [show s0.regs 5 = BitVec.ofNat w 0 from hr5', show s0.regs 3 = BitVec.ofNat w (rem + 1) from hr3',
              h0nat, bv_toNat_ofNat_lt hrem_lt]; omega
        exact detExec_branchLt_true (st := s0) hh (by simpa [s0] using hg20) hlt
      have hbranch : ∀ (c : Bool),
          let bitV : BitVec w := if c then BitVec.ofNat w 1 else 0
          let sG : RAMState w := { s0 with pc := pcW + 23, regs := Function.update regs 2 bitV }
          let pref' : Fin (idx + 1) → Bool := fun j => if h : j.1 < idx then pref ⟨j.1, h⟩ else c
          haltsWithin prog (f - 2) sG ∧
          evalCount p prog (f - 2) sG =
            ∑ suf : Fin rem → Bool, val fun j =>
              if h : j.1 < idx + 1 then pref' ⟨j.1, h⟩ else suf ⟨j.1 - (idx + 1), by omega⟩ := by
        intro c
        dsimp only
        let bitV : BitVec w := if c then BitVec.ofNat w 1 else 0
        let sG : RAMState w := { s0 with pc := pcW + 23, regs := Function.update regs 2 bitV }
        let pref' : Fin (idx + 1) → Bool := fun j => if h : j.1 < idx then pref ⟨j.1, h⟩ else c
        have hsumNew : (∑ k : Fin idx, if pref k then 2 ^ k.1 else 0) + (if c then 2 ^ idx else 0) =
            ∑ k : Fin (idx + 1), if pref' k then 2 ^ k.1 else 0 := by
          rw [Fin.sum_univ_castSucc]; congr 1
          · refine Finset.sum_congr rfl fun k _ => by simp [pref', k.2]
          · simp [pref']
        have hcond : ∃ kC rC, kC ≤ 2 ∧
            rC 0 = BitVec.ofNat w (∑ k : Fin (idx + 1), if pref' k then 2 ^ k.1 else 0) ∧
            rC 1 = r1Val ∧ rC 3 = BitVec.ofNat w (rem + 1) ∧ rC 4 = BitVec.ofNat w (2 ^ idx) ∧
            rC 5 = BitVec.ofNat w 0 ∧ rC 6 = BitVec.ofNat w 1 ∧ rC 7 = r7Val ∧
            DetExec prog kC sG { st with pc := pcW + 26, regs := rC } := by
          cases c
          · have hge : ¬ (sG.regs 5).toNat < (sG.regs 2).toNat := by simp [sG, hr5', bitV, h0nat]
            have dC1 : DetExec prog 1 sG { sG with pc := pcW + 24 } := by
              simpa [sG, add_assoc] using detExec_branchLt_false (st := sG) hh (by simpa [sG] using hg23) hge
            have dC2 : DetExec prog 1 { sG with pc := pcW + 24 } { st with pc := pcW + 26, regs := sG.regs } := by
              have hlt : (sG.regs 5).toNat < (sG.regs 6).toNat := by simp [sG, hr5', hr6', h0nat, h1nat]
              simpa [sG, s0] using detExec_branchLt_true (st := { sG with pc := pcW + 24 }) hh (by simpa [sG] using hg24) hlt
            refine ⟨2, sG.regs, by omega, ?_, by simp [sG, hr1'], by simp [sG, hr3'], by simp [sG, hr4'],
              by simp [sG, hr5'], by simp [sG, hr6'], by simp [sG, hr7'], dC1.trans dC2⟩
            simp only [sG, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2), hr0', ← hsumNew, Bool.false_eq_true, ite_false, add_zero]
          · have hlt : (sG.regs 5).toNat < (sG.regs 2).toNat := by simp [sG, hr5', bitV, h0nat, h1nat]
            have dC1 := detExec_branchLt_true (st := sG) hh (by simpa [sG] using hg23) hlt
            let rC := Function.update sG.regs 0 (BitVec.ofNat w (∑ k : Fin (idx + 1), if pref' k then 2 ^ k.1 else 0))
            have hadd : sG.regs 0 + sG.regs 4 = BitVec.ofNat w (∑ k : Fin (idx + 1), if pref' k then 2 ^ k.1 else 0) := by
              simp only [sG, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
                Function.update_of_ne (by decide : (4 : Fin 8) ≠ 2), hr0', hr4', bv_ofNat_add]
              rw [← hsumNew]; simp
            have dC2 : DetExec prog 1 { sG with pc := pcW + 25 } { st with pc := pcW + 26, regs := rC } := by
              have := detExec_plain_one (st := { sG with pc := pcW + 25 }) hh (by simpa [sG] using hg25) rfl
              have hseq : stepPlain (.add 0 0 4) { sG with pc := pcW + 25 } = { st with pc := pcW + 26, regs := rC } := by
                dsimp only [stepPlain]
                rw [hadd]
              rwa [hseq] at this
            refine ⟨2, rC, by omega, by simp [rC], by simp [rC, sG, hr1'], by simp [rC, sG, hr3'],
              by simp [rC, sG, hr4'], by simp [rC, sG, hr5'], by simp [rC, sG, hr6'], by simp [rC, sG, hr7'], dC1.trans dC2⟩
        obtain ⟨kC, rC, hkC, hC0, hC1, hC3, hC4, hC5, hC6, hC7, dC⟩ := hcond
        have dAdv := detExec_plainSeq [.add 4 4 4, .sub 3 3 6]
          (flatSubAt hAt (off := 26) [.add 4 4 4, .sub 3 3 6] (by simp [phase3bWord1Prog])
            (fun i hi => by simp at hi; interval_cases i <;> rfl))
          (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
          { st with pc := pcW + 26, regs := rC } rfl hh
        let sA := execPlain [.add 4 4 4, .sub 3 3 6] { st with pc := pcW + 26, regs := rC }
        have hsub1 : BitVec.ofNat w (rem + 1) - BitVec.ofNat w 1 = BitVec.ofNat w rem := by
          simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := rem + 1) (b := 1) (by omega) hrem_lt
        have h2pow : BitVec.ofNat w (2 ^ idx) + BitVec.ofNat w (2 ^ idx) = BitVec.ofNat w (2 ^ (idx + 1)) := by
          rw [bv_ofNat_add, pow_succ]; congr 1; omega
        have dBack : DetExec prog 1 sA { st with pc := pcW + 20, regs := sA.regs } := by
          have hlt : (sA.regs 5).toNat < (sA.regs 6).toNat := by simp [sA, execPlain, stepPlain, hC5, hC6, h0nat, h1nat]
          have := detExec_branchLt_true (st := sA) (by simp [sA, execPlain, stepPlain, hh])
            (by rw [show sA.pc = pcW + 28 by simp [sA, execPlain, stepPlain]]; exact hg28) hlt
          have hseq : { sA with pc := pcW + 20 } = { st with pc := pcW + 20, regs := sA.regs } := by
            cases st; simp [sA, execPlain, stepPlain]
          rwa [hseq] at this
        have dStep : DetExec prog (kC + 2 + 1) sG { st with pc := pcW + 20, regs := sA.regs } :=
          (dC.trans (by simpa [sA] using dAdv)).trans dBack
        obtain ⟨hh_ih, hev_ih⟩ := ih (idx + 1) (by omega) pref' sA.regs
          (by simp [sA, execPlain, stepPlain, hC0])
          (by simp [sA, execPlain, stepPlain, hC1])
          (by simp [sA, execPlain, stepPlain, hC3, hC6, hsub1])
          (by simp [sA, execPlain, stepPlain, hC4, h2pow])
          (by simp [sA, execPlain, stepPlain, hC5])
          (by simp [sA, execPlain, stepPlain, hC6])
          (by simp [sA, execPlain, stepPlain, hC7])
          (f - 2 - (kC + 2 + 1)) (by omega)
        refine ⟨dStep.haltsWithin (by omega) hh_ih, ?_⟩
        rw [dStep.evalCount_eq p (by omega), hev_ih]
      have hGF := hbranch false
      have hGT := hbranch true
      have hhG : haltsWithin prog (f - 1) { s0 with pc := pcW + 22 } :=
        haltsWithin_guessStep (st := { s0 with pc := pcW + 22 }) hh (by simpa [s0] using hg22) (by omega)
          (by simpa [s0, Nat.sub_sub, add_assoc] using hGF.1)
          (by simpa [s0, Nat.sub_sub, add_assoc] using hGT.1)
      refine ⟨d1.haltsWithin (by omega) hhG, ?_⟩
      rw [d1.evalCount_eq p (by omega),
          evalCount_guessStep p (st := { s0 with pc := pcW + 22 }) hh (by simpa [s0] using hg22) (by omega)]
      simp only [s0, Nat.sub_sub, show 1 + 1 = 2 by rfl, show pcW + 22 + 1 = pcW + 23 by omega]
      rw [show ({ s0 with pc := pcW + 23, regs := Function.update regs 2 0 } : RAMState w) =
            { s0 with pc := pcW + 23, regs := Function.update regs 2 (if false then BitVec.ofNat w 1 else 0) } from rfl,
          show ({ s0 with pc := pcW + 23, regs := Function.update regs 2 (BitVec.ofNat w 1) } : RAMState w) =
            { s0 with pc := pcW + 23, regs := Function.update regs 2 (if true then BitVec.ofNat w 1 else 0) } from rfl]
      rw [hGF.2, hGT.2]
      symm
      rw [Fintype.sum_equiv (finBoolSuccEquiv rem) _
        (fun pr : Bool × (Fin rem → Bool) =>
          val fun j => if h : j.1 < idx then pref ⟨j.1, h⟩ else (finBoolSuccEquiv rem).symm pr ⟨j.1 - idx, by omega⟩)
        (fun g => by simp only [Equiv.symm_apply_apply])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun suf _ => congrArg val (funext fun j => ?_)
      · by_cases h1 : j.1 < idx
        · simp [h1, show j.1 < idx + 1 by omega]
        · by_cases h2 : j.1 = idx
          · simp [h2, finBoolSuccEquiv]
          · have hlt : ¬ j.1 < idx + 1 := by omega
            have hsub' : j.1 - idx = (j.1 - (idx + 1)) + 1 := by omega
            simp only [dif_neg h1, dif_neg hlt, finBoolSuccEquiv, Equiv.coe_fn_symm_mk]
            have hfin : (⟨j.1 - idx, by omega⟩ : Fin (rem + 1)) = (⟨j.1 - (idx + 1), by omega⟩ : Fin rem).succ := Fin.ext hsub'
            rw [hfin, Fin.cases_succ]
      · by_cases h1 : j.1 < idx
        · simp [h1, show j.1 < idx + 1 by omega]
        · by_cases h2 : j.1 = idx
          · simp [h2, finBoolSuccEquiv]
          · have hlt : ¬ j.1 < idx + 1 := by omega
            have hsub' : j.1 - idx = (j.1 - (idx + 1)) + 1 := by omega
            simp only [dif_neg h1, dif_neg hlt, finBoolSuccEquiv, Equiv.coe_fn_symm_mk]
            have hfin : (⟨j.1 - idx, by omega⟩ : Fin (rem + 1)) = (⟨j.1 - (idx + 1), by omega⟩ : Fin rem).succ := Fin.ext hsub'
            rw [hfin, Fin.cases_succ]
  obtain ⟨hhL, hevL⟩ := hloop subLen 0 (by omega) Fin.elim0 regs0 (by simpa using hr0) hr1 hr3 hr4 hr5 hr6 hr7 fuel hfuel
  refine ⟨hhL, ?_⟩
  rw [hevL]
  exact Finset.sum_congr rfl fun bits _ => congrArg val (funext fun j => by simp)

/-- Packed `s`-th `w`-bit word of a bit vector `v : Fin aw → Bool`. -/
private def sliceWord {w aw : ℕ} (v : Fin aw → Bool) (s : ℕ) : BitVec w :=
  let subLen := min w (aw - s * w)
  BitVec.ofNat w (∑ off : Fin subLen,
    if hoff : s * w + off.1 < aw then if v ⟨s * w + off.1, hoff⟩ then 2 ^ off.1 else 0 else 0)

/-- Phase 3b word loop (`pcW .. pcW + 50`, exiting to `pcW + 51`): guesses `aw` bits packed into
`(aw + w - 1) / w` consecutive words at `ζBufBase + startOff .. ζBufBase + startOff + numW - 1`. -/
private lemma phase3b_wordLoop (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pc3b pcW SBase memBound ζBufBase startOff aw : ℕ}
    (hAt1 : progAt prog pcW (phase3bWord1Prog pcW))
    (hAt2 : progAt prog (pcW + 29) (phase3bWord2Prog pc3b pcW))
    (hDisj1 : memBound + 19 ≤ SBase) (hDisj2 : SBase + 32 ≤ ζBufBase)
    (hBound : ζBufBase + startOff + (aw + w - 1) / w < 2 ^ w)
    (haw_lt : aw < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmZB : st.mem (SBase + 5) = BitVec.ofNat w ζBufBase)
    (hmOff : st.mem (SBase + 18) = BitVec.ofNat w startOff)
    (regs0 : Fin 8 → BitVec w)
    (hr1 : regs0 1 = BitVec.ofNat w aw) (hr7 : regs0 7 = BitVec.ofNat w SBase)
    (remFuel : ℕ) (val : (Fin aw → Bool) → ZMod p)
    (hCont : ∀ (bits : Fin aw → Bool) (regs : Fin 8 → BitVec w),
      regs 7 = BitVec.ofNat w SBase →
      let numW := (aw + w - 1) / w
      let mem' : ℕ → BitVec w := fun a =>
        if a = SBase + 18 then BitVec.ofNat w (startOff + numW)
        else if a = SBase + 20 then if numW = 0 then st.mem (SBase + 20) else BitVec.ofNat w 0
        else if h : ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + numW then
          sliceWord bits (a - (ζBufBase + startOff))
        else st.mem a
      let stC : RAMState w := { st with pc := pcW + 51, regs := regs, mem := mem' }
      haltsWithin prog remFuel stC ∧ evalCount p prog remFuel stC = val bits)
    (fuel : ℕ) (hfuel : 50 * aw + 6 + remFuel ≤ fuel) :
    haltsWithin prog fuel { st with pc := pcW, regs := regs0 } ∧
    evalCount p prog fuel { st with pc := pcW, regs := regs0 } =
      ∑ bits : Fin aw → Bool, val bits := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hg0 : prog[pcW + 0]? = some (.loadImm 5 0) := progAt_getElem? hAt1 (by simp [phase3bWord1Prog]) _ rfl
  have hg1 : prog[pcW + 1]? = some (.branchLt 5 1 (pcW + 5)) := progAt_getElem? hAt1 (by simp [phase3bWord1Prog]) _ rfl
  have hAtJExit : progAt prog (pcW + 2) (jmp (pcW + 51)) :=
    flatSubAt hAt1 (off := 2) (jmp (pcW + 51)) (by simp [phase3bWord1Prog, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  have hAtLTW : progAt prog (pcW + 5) (loadTape 2 7) :=
    flatSubAt hAt1 (off := 5) (loadTape 2 7) (by simp [phase3bWord1Prog, loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl)
  have hg9 : prog[pcW + 9]? = some (.branchLt 1 2 (pcW + 14)) := progAt_getElem? hAt1 (by simp [phase3bWord1Prog]) _ rfl
  have hg10 : prog[pcW + 10]? = some (.add 3 2 5) := progAt_getElem? hAt1 (by simp [phase3bWord1Prog]) _ rfl
  have hAtJSub : progAt prog (pcW + 11) (jmp (pcW + 15)) :=
    flatSubAt hAt1 (off := 11) (jmp (pcW + 15)) (by simp [phase3bWord1Prog, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  have hg14 : prog[pcW + 14]? = some (.add 3 1 5) := progAt_getElem? hAt1 (by simp [phase3bWord1Prog]) _ rfl
  let bitInitSeq : RAMProgram := [.sub 1 1 3, .loadImm 0 0, .loadImm 4 1, .loadImm 5 0, .loadImm 6 1]
  have hAtBInit : progAt prog (pcW + 15) bitInitSeq :=
    flatSubAt hAt1 (off := 15) bitInitSeq (by simp [phase3bWord1Prog, bitInitSeq]) (fun i hi => by simp [bitInitSeq] at hi; interval_cases i <;> rfl)
  have hAtSV20 : progAt prog (pcW + 29) (storeVar 20 1) :=
    by simpa using flatSubAt hAt2 (off := 0) (storeVar 20 1) (by simp [phase3bWord2Prog, storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl)
  have hAtLV5 : progAt prog (pcW + 32) (loadVar 2 5) :=
    by simpa [add_assoc] using flatSubAt hAt2 (off := 3) (loadVar 2 5) (by simp [phase3bWord2Prog, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtLV18 : progAt prog (pcW + 35) (loadVar 3 18) :=
    by simpa [add_assoc] using flatSubAt hAt2 (off := 6) (loadVar 3 18) (by simp [phase3bWord2Prog, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  let storeWSeq : RAMProgram := [.add 2 2 3, .storeMem 2 0, .loadImm 4 1, .add 3 3 4]
  have hAtSWSeq : progAt prog (pcW + 38) storeWSeq :=
    by simpa [add_assoc] using flatSubAt hAt2 (off := 9) storeWSeq (by simp [phase3bWord2Prog, storeWSeq]) (fun i hi => by simp [storeWSeq] at hi; interval_cases i <;> rfl)
  have hAtSV18 : progAt prog (pcW + 42) (storeVar 18 3) :=
    by simpa [add_assoc] using flatSubAt hAt2 (off := 13) (storeVar 18 3) (by simp [phase3bWord2Prog, storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl)
  have hAtLV20 : progAt prog (pcW + 45) (loadVar 1 20) :=
    by simpa [add_assoc] using flatSubAt hAt2 (off := 16) (loadVar 1 20) (by simp [phase3bWord2Prog, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtJLoop : progAt prog (pcW + 48) (jmp pcW) :=
    by simpa [add_assoc] using flatSubAt hAt2 (off := 19) (jmp pcW) (by simp [phase3bWord2Prog, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  -- Strong induction on remaining bits `rem` (`s * w + rem = aw` when `rem > 0`, or `rem = 0` with `s = numW`)
  have hloop : ∀ (rem : ℕ), ∀ (s : ℕ),
      (rem = 0 → s = (aw + w - 1) / w) →
      (0 < rem → s * w + rem = aw) →
      ∀ (pref : Fin (aw - rem) → Bool) (regs : Fin 8 → BitVec w),
        regs 1 = BitVec.ofNat w rem → regs 7 = BitVec.ofNat w SBase →
        let mCur : ℕ → BitVec w := fun a =>
          if a = SBase + 18 then BitVec.ofNat w (startOff + s)
          else if a = SBase + 20 then if s = 0 then st.mem (SBase + 20) else BitVec.ofNat w rem
          else if h : ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + s then
            let idx := a - (ζBufBase + startOff)
            BitVec.ofNat w (∑ off : Fin (min w (aw - idx * w)),
              if hoff : idx * w + off.1 < aw - rem then
                if pref ⟨idx * w + off.1, hoff⟩ then 2 ^ off.1 else 0
              else 0)
          else st.mem a
        ∀ f, 50 * rem + 6 + remFuel ≤ f →
          let stL : RAMState w := { st with pc := pcW, regs := regs, mem := mCur }
          haltsWithin prog f stL ∧
          evalCount p prog f stL =
            ∑ suf : Fin rem → Bool, val fun j =>
              if h : j.1 < aw - rem then pref ⟨j.1, h⟩ else suf ⟨j.1 - (aw - rem), by omega⟩ := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro s hs0 hsPos pref regs hr1' hr7'
      dsimp only
      intro f hf
      let mCur : ℕ → BitVec w := fun a =>
        if a = SBase + 18 then BitVec.ofNat w (startOff + s)
        else if a = SBase + 20 then if s = 0 then st.mem (SBase + 20) else BitVec.ofNat w rem
        else if h : ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + s then
          let idx := a - (ζBufBase + startOff)
          BitVec.ofNat w (∑ off : Fin (min w (aw - idx * w)),
            if hoff : idx * w + off.1 < aw - rem then
              if pref ⟨idx * w + off.1, hoff⟩ then 2 ^ off.1 else 0
            else 0)
        else st.mem a
      have hm_unch : ∀ a, a ≠ SBase + 18 → a ≠ SBase + 20 → a < ζBufBase → mCur a = st.mem a :=
        fun a h18 h20 ha => by dsimp only [mCur]; rw [if_neg h18, if_neg h20, dif_neg (by omega)]
      let s0 : RAMState w := { st with pc := pcW, regs := regs, mem := mCur }
      let r0 := Function.update regs 5 (BitVec.ofNat w 0)
      have d0 : DetExec prog 1 s0 { s0 with pc := pcW + 1, regs := r0 } := by
        have := detExec_plain_one (st := s0) hh (by simpa [s0] using hg0) rfl
        simpa [s0, stepPlain, r0] using this
      rcases Nat.eq_zero_or_pos rem with rfl | hremPos
      · -- Base case `rem = 0`: exit loop to `pcW + 51`
        have hsE : s = (aw + w - 1) / w := hs0 rfl
        have d1 : DetExec prog 1 { s0 with pc := pcW + 1, regs := r0 } { s0 with pc := pcW + 2, regs := r0 } := by
          have hge : ¬ (r0 5).toNat < (r0 1).toNat := by simp [r0, hr1', h0nat]
          simpa [s0, add_assoc] using detExec_branchLt_false (st := { s0 with pc := pcW + 1, regs := r0 }) hh (by simpa [s0] using hg1) hge
        have d2 := detExec_jmp (by omega) hAtJExit { s0 with pc := pcW + 2, regs := r0 } rfl hh
        let rFin := Function.update (Function.update r0 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)
        let bits : Fin aw → Bool := fun j => pref ⟨j.1, by omega⟩
        have hmFin : mCur = fun a =>
            if a = SBase + 18 then BitVec.ofNat w (startOff + (aw + w - 1) / w)
            else if a = SBase + 20 then if (aw + w - 1) / w = 0 then st.mem (SBase + 20) else BitVec.ofNat w 0
            else if h : ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + (aw + w - 1) / w then
              sliceWord bits (a - (ζBufBase + startOff))
            else st.mem a := by
          funext a; simp only [mCur, sliceWord, hsE]
          by_cases h18 : a = SBase + 18
          · simp [h18]
          · simp only [h18, ↓reduceIte]
            by_cases h20 : a = SBase + 20
            · simp [h20]
            · simp only [h20, ↓reduceIte]
              by_cases hbuf : ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + (aw + w - 1) / w
              · simp [hbuf, bits]
              · simp [hbuf]
        obtain ⟨hhC, hevC⟩ := hCont bits rFin (by simp [rFin, r0, hr7'])
        have dAll : DetExec prog 5 s0 { st with pc := pcW + 51, regs := rFin, mem := mCur } := by
          simpa [s0, rFin] using (d0.trans d1).trans d2
        rw [hmFin] at dAll
        refine ⟨dAll.haltsWithin (by omega) (haltsWithin_mono prog (by omega) hhC), ?_⟩
        rw [dAll.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p prog hhC (by omega), hevC]
        rw [Finset.univ_unique, Finset.sum_singleton]
        congr 1; funext j; simp [bits, show j.1 < aw - 0 by omega]
      · -- Recursive step `0 < rem`: guess next `subLen = min w rem` bits
        have hsw : s * w + rem = aw := hsPos hremPos
        have hs_lt : s < (aw + w - 1) / w := by
          have hmul : (s + 1) * w = s * w + w := by ring
          have : (s + 1) * w ≤ aw + w - 1 := by omega
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s) ((Nat.le_div_iff_mul_le (by omega)).mpr this)
        have hrem_le : rem ≤ aw := by omega
        have d1 : DetExec prog 1 { s0 with pc := pcW + 1, regs := r0 } { s0 with pc := pcW + 5, regs := r0 } := by
          have hlt : (r0 5).toNat < (r0 1).toNat := by
            simp only [r0, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 8) ≠ 5), hr1',
              h0nat, bv_toNat_ofNat_lt (show rem < 2 ^ w by omega)]
            exact hremPos
          exact detExec_branchLt_true (st := { s0 with pc := pcW + 1, regs := r0 }) hh (by simpa [s0] using hg1) hlt
        have d2 := detExec_loadTape (dst := 2) (idx := 7) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
          hAtLTW { s0 with pc := pcW + 5, regs := r0 } rfl hh (by simp [r0, hr7']) (by omega)
          (by dsimp only [s0]; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmB) (by omega)
        have hmW' : mCur (memBound + 7) = BitVec.ofNat w w := by
          rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmW
        let r2 := Function.update (Function.update r0 6 (BitVec.ofNat w (memBound + 7))) 2 (BitVec.ofNat w w)
        let subLen : ℕ := min w rem
        have hsubPos : 0 < subLen := lt_min (by omega) hremPos
        have hsubLeW : subLen ≤ w := Nat.min_le_left w rem
        have hsubLeR : subLen ≤ rem := Nat.min_le_right w rem
        have hMinStep : ∃ kMin rMin, kMin ≤ 5 ∧
            rMin 1 = BitVec.ofNat w rem ∧ rMin 3 = BitVec.ofNat w subLen ∧ rMin 7 = BitVec.ofNat w SBase ∧
            DetExec prog kMin { s0 with pc := pcW + 9, regs := r2 } { s0 with pc := pcW + 15, regs := rMin } := by
          by_cases hlt : rem < w
          · have hsubE : subLen = rem := Nat.min_eq_right (by omega)
            have hblt : (r2 1).toNat < (r2 2).toNat := by
              simp only [r2, r0, Function.update_self,
                Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2),
                Function.update_of_ne (by decide : (1 : Fin 8) ≠ 6),
                Function.update_of_ne (by decide : (1 : Fin 8) ≠ 5), hr1',
                bv_toNat_ofNat_lt (show rem < 2 ^ w by omega), bv_toNat_ofNat_lt hw_lt]
              exact hlt
            have dA := detExec_branchLt_true (st := { s0 with pc := pcW + 9, regs := r2 }) hh hg9 hblt
            let rB := Function.update r2 3 (BitVec.ofNat w subLen)
            have dB : DetExec prog 1 { s0 with pc := pcW + 14, regs := r2 } { s0 with pc := pcW + 15, regs := rB } := by
              have hadd : r2 1 + r2 5 = BitVec.ofNat w subLen := by simp [r2, r0, hr1', hsubE]
              have := detExec_plain_one (st := { s0 with pc := pcW + 14, regs := r2 }) hh hg14 rfl
              simpa [stepPlain, hadd, rB, add_assoc] using this
            refine ⟨2, rB, by omega, by simp [rB, r2, r0, hr1'], by simp [rB], by simp [rB, r2, r0, hr7'], dA.trans dB⟩
          · have hsubE : subLen = w := Nat.min_eq_left (by omega)
            have hbge : ¬ (r2 1).toNat < (r2 2).toNat := by
              simp only [r2, r0, Function.update_self,
                Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2),
                Function.update_of_ne (by decide : (1 : Fin 8) ≠ 6),
                Function.update_of_ne (by decide : (1 : Fin 8) ≠ 5), hr1',
                bv_toNat_ofNat_lt (show rem < 2 ^ w by omega), bv_toNat_ofNat_lt hw_lt]
              exact hlt
            have dA : DetExec prog 1 { s0 with pc := pcW + 9, regs := r2 } { s0 with pc := pcW + 10, regs := r2 } := by
              simpa [add_assoc] using detExec_branchLt_false (st := { s0 with pc := pcW + 9, regs := r2 }) hh hg9 hbge
            let rA := Function.update r2 3 (BitVec.ofNat w subLen)
            have dB : DetExec prog 1 { s0 with pc := pcW + 10, regs := r2 } { s0 with pc := pcW + 11, regs := rA } := by
              have hadd : r2 2 + r2 5 = BitVec.ofNat w subLen := by simp [r2, r0, hsubE]
              have := detExec_plain_one (st := { s0 with pc := pcW + 10, regs := r2 }) hh hg10 rfl
              simpa [stepPlain, hadd, rA, add_assoc] using this
            have dC := detExec_jmp (by omega) hAtJSub { s0 with pc := pcW + 11, regs := rA } rfl hh
            let rB := Function.update (Function.update rA 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)
            refine ⟨5, rB, by omega, by simp [rB, rA, r2, r0, hr1'], by simp [rB, rA], by simp [rB, rA, r2, r0, hr7'],
              (dA.trans dB).trans (by simpa [rB] using dC)⟩
        obtain ⟨kMin, rMin, hkMin, hrM1, hrM3, hrM7, dMin⟩ := hMinStep
        have dBInit := detExec_plainSeq bitInitSeq hAtBInit
          (by intro i hi; simp [bitInitSeq] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
          { s0 with pc := pcW + 15, regs := rMin } rfl hh
        let sBI := execPlain bitInitSeq { s0 with pc := pcW + 15, regs := rMin }
        have hsubR : BitVec.ofNat w rem - BitVec.ofNat w subLen = BitVec.ofNat w (rem - subLen) :=
          bv_ofNat_sub hsubLeR (by omega)
        have hsBI_eq : execPlain bitInitSeq { s0 with pc := pcW + 15, regs := rMin } =
            { st with pc := pcW + 20, regs := sBI.regs, mem := mCur } := by
          cases st; simp [sBI, bitInitSeq, execPlain, stepPlain, s0]
        have dPre : DetExec prog (1 + 1 + 4 + kMin + 5) s0 { st with pc := pcW + 20, regs := sBI.regs, mem := mCur } := by
          have hd2' : DetExec prog 4 { s0 with pc := pcW + 5, regs := r0 } { s0 with pc := pcW + 9, regs := r2 } := by
            simpa [s0, r2, hmW', add_assoc] using d2
          have hdBI' : DetExec prog 5 { s0 with pc := pcW + 15, regs := rMin } { st with pc := pcW + 20, regs := sBI.regs, mem := mCur } := by
            simpa [bitInitSeq, hsBI_eq] using dBInit
          exact (((d0.trans d1).trans hd2').trans dMin).trans hdBI'
        let rem' := rem - subLen
        have hrem'_lt : rem' < rem := by omega
        -- Apply `phase3b_bitLoop` to guess the `subLen` bits of word `s`
        have hBit := phase3b_bitLoop p hw hAt1 subLen hsubLeW { st with mem := mCur } hh
          (BitVec.ofNat w rem') (BitVec.ofNat w SBase)
          (50 * rem' + 29 + remFuel)
          (fun chunk =>
            let pref' : Fin (aw - rem') → Bool := fun j =>
              if h : j.1 < aw - rem then pref ⟨j.1, h⟩ else chunk ⟨j.1 - (aw - rem), by omega⟩
            ∑ suf : Fin rem' → Bool, val fun j =>
              if h : j.1 < aw - rem' then pref' ⟨j.1, h⟩ else suf ⟨j.1 - (aw - rem'), by omega⟩)
          (fun chunk regsB hrB0 hrB1 hrB7 => by
            dsimp only
            let pref' : Fin (aw - rem') → Bool := fun j =>
              if h : j.1 < aw - rem then pref ⟨j.1, h⟩ else chunk ⟨j.1 - (aw - rem), by omega⟩
            -- Execute `phase3bWord2` (pcW + 29 .. pcW + 50, 22 steps)
            have dW1 := detExec_storeVar (src := 1) (idx := 20) (SBase := SBase) (by decide)
              hAtSV20 { st with pc := pcW + 29, regs := regsB, mem := mCur } rfl hh hrB7 (by omega)
            let rW1 := Function.update regsB 6 (BitVec.ofNat w (SBase + 20))
            have hrW1_7 : rW1 7 = BitVec.ofNat w SBase := by simp [rW1, hrB7]
            let mW1 := Function.update mCur (SBase + 20) (BitVec.ofNat w rem')
            have dW2 := detExec_loadVar (dst := 2) (idx := 5) (SBase := SBase) (by decide) (by decide)
              hAtLV5 { st with pc := pcW + 32, regs := rW1, mem := mW1 } rfl hh hrW1_7 (by omega)
            have hmW1_5 : mW1 (SBase + 5) = BitVec.ofNat w ζBufBase := by
              dsimp only [mW1]; rw [Function.update_of_ne (by omega), hm_unch _ (by omega) (by omega) (by omega)]; exact hmZB
            let rW2 := Function.update (Function.update rW1 6 (BitVec.ofNat w (SBase + 5))) 2 (BitVec.ofNat w ζBufBase)
            have hrW2_7 : rW2 7 = BitVec.ofNat w SBase := by simp [rW2, hrW1_7]
            have dW3 := detExec_loadVar (dst := 3) (idx := 18) (SBase := SBase) (by decide) (by decide)
              hAtLV18 { st with pc := pcW + 35, regs := rW2, mem := mW1 } rfl hh hrW2_7 (by omega)
            have hmW1_18 : mW1 (SBase + 18) = BitVec.ofNat w (startOff + s) := by
              dsimp only [mW1]; rw [Function.update_of_ne (by omega)]; simp [mCur]
            let rW3 := Function.update (Function.update rW2 6 (BitVec.ofNat w (SBase + 18))) 3 (BitVec.ofNat w (startOff + s))
            have hrW3_7 : rW3 7 = BitVec.ofNat w SBase := by simp [rW3, hrW2_7]
            have dW4 := detExec_plainSeq storeWSeq hAtSWSeq
              (by intro i hi; simp [storeWSeq] at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl)
              { st with pc := pcW + 38, regs := rW3, mem := mW1 } rfl hh
            let sW4 := execPlain storeWSeq { st with pc := pcW + 38, regs := rW3, mem := mW1 }
            have hsW4_7 : sW4.regs 7 = BitVec.ofNat w SBase := by simp [sW4, storeWSeq, execPlain, stepPlain, hrW3_7]
            have hsW4_3 : sW4.regs 3 = BitVec.ofNat w (startOff + (s + 1)) := by
              simp [sW4, storeWSeq, execPlain, stepPlain, rW3, bv_ofNat_add, add_assoc]
            let mW4 := Function.update mW1 (ζBufBase + startOff + s) (packSubWord chunk)
            have hsW4_mem : sW4.mem = mW4 := by
              simp only [sW4, storeWSeq, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, rW3, rW2, rW1,
                Function.update_self, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3),
                Function.update_of_ne (by decide : (2 : Fin 8) ≠ 6),
                Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
                Function.update_of_ne (by decide : (0 : Fin 8) ≠ 3),
                Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
                hrB0, bv_ofNat_add,
                show ζBufBase + (startOff + s) = ζBufBase + startOff + s by omega,
                bv_toNat_ofNat_lt (show ζBufBase + startOff + s < 2 ^ w by omega)]
              rfl
            have dW5 := detExec_storeVar (src := 3) (idx := 18) (SBase := SBase) (by decide)
              hAtSV18 { st with pc := pcW + 42, regs := sW4.regs, mem := mW4 } rfl hh hsW4_7 (by omega)
            let rW5 := Function.update sW4.regs 6 (BitVec.ofNat w (SBase + 18))
            have hrW5_7 : rW5 7 = BitVec.ofNat w SBase := by simp [rW5, hsW4_7]
            let mW5 := Function.update mW4 (SBase + 18) (BitVec.ofNat w (startOff + (s + 1)))
            have dW6 := detExec_loadVar (dst := 1) (idx := 20) (SBase := SBase) (by decide) (by decide)
              hAtLV20 { st with pc := pcW + 45, regs := rW5, mem := mW5 } rfl hh hrW5_7 (by omega)
            have hmW5_20 : mW5 (SBase + 20) = BitVec.ofNat w rem' := by
              dsimp only [mW5, mW4, mW1]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
            let rW6 := Function.update (Function.update rW5 6 (BitVec.ofNat w (SBase + 20))) 1 (BitVec.ofNat w rem')
            have hrW6_7 : rW6 7 = BitVec.ofNat w SBase := by simp [rW6, hrW5_7]
            have dW7 := detExec_jmp (by omega) hAtJLoop { st with pc := pcW + 48, regs := rW6, mem := mW5 } rfl hh
            let rNext := Function.update (Function.update rW6 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)
            -- Show `mW5` matches the induction invariant for `(rem', s + 1, pref')`
            have hmNext : mW5 = fun a =>
                if a = SBase + 18 then BitVec.ofNat w (startOff + (s + 1))
                else if a = SBase + 20 then if s + 1 = 0 then st.mem (SBase + 20) else BitVec.ofNat w rem'
                else if h : ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + (s + 1) then
                  let idx := a - (ζBufBase + startOff)
                  BitVec.ofNat w (∑ off : Fin (min w (aw - idx * w)),
                    if hoff : idx * w + off.1 < aw - rem' then
                      if pref' ⟨idx * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                    else 0)
                else st.mem a := by
              funext a; dsimp only [mW5, mW4, mW1]
              by_cases h18 : a = SBase + 18
              · subst h18; simp
              · rw [Function.update_of_ne h18, if_neg h18]
                by_cases h20 : a = SBase + 20
                · subst h20
                  rw [Function.update_of_ne (by omega), Function.update_self, if_pos rfl, if_neg (by omega)]
                · rw [if_neg h20]
                  by_cases haS : a = ζBufBase + startOff + s
                  · subst haS
                    rw [Function.update_self, dif_pos (by omega)]
                    unfold packSubWord; congr 1
                    have hidxS : ζBufBase + startOff + s - (ζBufBase + startOff) = s := by omega
                    have hminEq : min w (aw - (ζBufBase + startOff + s - (ζBufBase + startOff)) * w) = subLen := by
                      simp [hidxS, subLen, show aw - s * w = rem by omega]
                    refine Fintype.sum_equiv (finCongr hminEq.symm) _ _ fun off => ?_
                    have hoff1 : s * w + off.1 < aw - rem' := by omega
                    have hnot : ¬ (s * w + off.1 < aw - rem) := by omega
                    simp only [finCongr_apply, Fin.val_cast, hidxS, dif_pos hoff1, pref', dif_neg hnot]
                    have hsub : aw - rem = s * w := by omega
                    exact congrArg (fun b : Bool => if b = true then 2 ^ off.1 else 0)
                      (congrArg chunk (Fin.ext (by dsimp only; rw [hsub]; omega)))
                  · rw [Function.update_of_ne haS, Function.update_of_ne h20]
                    dsimp only [mCur]; rw [if_neg h18, if_neg h20]
                    by_cases hbuf : ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + s
                    · rw [dif_pos hbuf, dif_pos (by omega)]
                      congr 1; refine Finset.sum_congr rfl fun off _ => ?_
                      have hltPrev : (a - (ζBufBase + startOff)) * w + off.1 < aw - rem := by
                        have hltS : a - (ζBufBase + startOff) < s := by omega
                        have h1 : (a - (ζBufBase + startOff) + 1) * w ≤ s * w := Nat.mul_le_mul_right w (by omega)
                        have h2 : (a - (ζBufBase + startOff) + 1) * w = (a - (ζBufBase + startOff)) * w + w := by ring
                        have h3 : off.1 < w := lt_of_lt_of_le off.2 (Nat.min_le_left _ _)
                        omega
                      simp only [dif_pos hltPrev, dif_pos (show (a - (ζBufBase + startOff)) * w + off.1 < aw - rem' by omega), pref']
                    · rw [dif_neg hbuf, dif_neg (by omega)]
            have dWAll : DetExec prog 22 { st with pc := pcW + 29, regs := regsB, mem := mCur }
                { st with pc := pcW, regs := rNext, mem := mW5 } := by
              have h1 : DetExec prog 3 { st with pc := pcW + 29, regs := regsB, mem := mCur }
                  { st with pc := pcW + 32, regs := rW1, mem := mW1 } := by
                simpa [rW1, mW1, hrB1, add_assoc] using dW1
              have h2 : DetExec prog 3 { st with pc := pcW + 32, regs := rW1, mem := mW1 }
                  { st with pc := pcW + 35, regs := rW2, mem := mW1 } := by
                simpa [rW2, hmW1_5, add_assoc] using dW2
              have h3 : DetExec prog 3 { st with pc := pcW + 35, regs := rW2, mem := mW1 }
                  { st with pc := pcW + 38, regs := rW3, mem := mW1 } := by
                simpa [rW3, hmW1_18, add_assoc] using dW3
              have h4 : DetExec prog 4 { st with pc := pcW + 38, regs := rW3, mem := mW1 }
                  { st with pc := pcW + 42, regs := sW4.regs, mem := mW4 } := by
                have hseq : execPlain storeWSeq { st with pc := pcW + 38, regs := rW3, mem := mW1 } =
                    { st with pc := pcW + 42, regs := sW4.regs, mem := mW4 } := by
                  change sW4 = _; rw [← hsW4_mem]; cases st; simp [sW4, storeWSeq, execPlain, stepPlain]
                simpa [storeWSeq, hseq] using dW4
              have h5 : DetExec prog 3 { st with pc := pcW + 42, regs := sW4.regs, mem := mW4 }
                  { st with pc := pcW + 45, regs := rW5, mem := mW5 } := by
                simpa [rW5, mW5, hsW4_3, add_assoc] using dW5
              have h6 : DetExec prog 3 { st with pc := pcW + 45, regs := rW5, mem := mW5 }
                  { st with pc := pcW + 48, regs := rW6, mem := mW5 } := by
                simpa [rW6, hmW5_20, add_assoc] using dW6
              have h7 : DetExec prog 3 { st with pc := pcW + 48, regs := rW6, mem := mW5 }
                  { st with pc := pcW, regs := rNext, mem := mW5 } := by
                simpa [rNext] using dW7
              exact (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7
            have hs0' : rem' = 0 → s + 1 = (aw + w - 1) / w := fun h0 => by
              have hle : rem ≤ w := by omega
              have hmul1 : (s + 1) * w = s * w + w := by ring
              have hmul2 : (s + 2) * w = s * w + 2 * w := by ring
              have h1 : (s + 1) * w ≤ aw + w - 1 := by omega
              have h2 : aw + w - 1 < (s + 2) * w := by omega
              have hge := (Nat.le_div_iff_mul_le (by omega)).mpr h1
              have hlt := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
              omega
            have hsP' : 0 < rem' → (s + 1) * w + rem' = aw := fun hp => by
              have hge : w ≤ rem := by omega
              have hminW : subLen = w := Nat.min_eq_left hge
              have : (s + 1) * w = s * w + w := by ring
              omega
            obtain ⟨hh_ih, hev_ih⟩ := ih rem' hrem'_lt (s + 1) hs0' hsP' pref' rNext
              (by simp [rNext, rW6]) (by simp [rNext, hrW6_7]) (50 * rem' + 6 + remFuel) (by omega)
            rw [← hmNext] at hh_ih hev_ih
            refine ⟨dWAll.haltsWithin (by omega) (haltsWithin_mono prog (by omega) hh_ih), ?_⟩
            rw [dWAll.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p prog hh_ih (by omega), hev_ih])
          sBI.regs
          (by simp [sBI, bitInitSeq, execPlain, stepPlain])
          (by simp [sBI, bitInitSeq, execPlain, stepPlain, hrM1, hrM3, hsubR, rem'])
          (by simp [sBI, bitInitSeq, execPlain, stepPlain, hrM3])
          (by simp [sBI, bitInitSeq, execPlain, stepPlain])
          (by simp [sBI, bitInitSeq, execPlain, stepPlain])
          (by simp [sBI, bitInitSeq, execPlain, stepPlain])
          (by simp [sBI, bitInitSeq, execPlain, stepPlain, hrM7])
          (f - (1 + 1 + 4 + kMin + 5))
          (by
            have hsub1 : 1 ≤ subLen := hsubPos
            have : 50 * subLen + 50 * rem' = 50 * rem := by omega
            omega)
        refine ⟨dPre.haltsWithin (by omega) hBit.1, ?_⟩
        rw [dPre.evalCount_eq p (by omega), hBit.2]
        -- Recombine `∑ chunk : Fin subLen → Bool, ∑ suf : Fin rem' → Bool` into `∑ suf : Fin rem → Bool`
        let eSplit : (Fin rem → Bool) ≃ (Fin subLen → Bool) × (Fin rem' → Bool) :=
          { toFun := fun g => (fun k => g ⟨k.1, by omega⟩, fun k => g ⟨subLen + k.1, by omega⟩)
            invFun := fun pr k => if h : k.1 < subLen then pr.1 ⟨k.1, h⟩ else pr.2 ⟨k.1 - subLen, by omega⟩
            left_inv := fun g => funext fun k => by
              dsimp only; split_ifs with h
              · rfl
              · exact congrArg g (Fin.ext (by dsimp only; omega))
            right_inv := fun pr => Prod.ext
              (funext fun k => by dsimp only; rw [dif_pos k.2])
              (funext fun k => by dsimp only; rw [dif_neg (by omega)]; exact congrArg pr.2 (Fin.ext (by dsimp only; omega))) }
        symm
        rw [Fintype.sum_equiv eSplit _
          (fun pr : (Fin subLen → Bool) × (Fin rem' → Bool) =>
            val fun j =>
              if h : j.1 < aw - rem then pref ⟨j.1, h⟩
              else if h2 : j.1 < aw - rem' then pr.1 ⟨j.1 - (aw - rem), by omega⟩
              else pr.2 ⟨j.1 - (aw - rem'), by omega⟩)
          (fun g => congrArg val (funext fun j => by
            dsimp only [eSplit, Equiv.coe_fn_mk]
            by_cases h1 : j.1 < aw - rem
            · simp [h1]
            · by_cases h2 : j.1 < aw - rem'
              · simp [h1, h2]
              · simp only [dif_neg h1, dif_neg h2]
                exact congrArg g (Fin.ext (by dsimp only; omega))))]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun chunk _ => Finset.sum_congr rfl fun suf _ =>
          congrArg val (funext fun j => by
            by_cases h1 : j.1 < aw - rem
            · simp [h1, show j.1 < aw - rem' by omega]
            · by_cases h2 : j.1 < aw - rem'
              · simp [h1, h2]
              · simp [h1, h2])
  obtain ⟨hhL, hevL⟩ := hloop aw 0 (fun h0 => by subst h0; simp [Nat.div_eq_of_lt (show w - 1 < w by omega)])
    (fun _ => by omega) (fun i => Fin.elim0 ⟨i.1, by omega⟩) regs0 hr1 hr7 fuel hfuel
  have hhL' : haltsWithin prog fuel { st with pc := pcW, regs := regs0 } := by
    convert hhL using 1; congr 1; funext a
    by_cases h18 : a = SBase + 18
    · subst h18; simp [hmOff]
    · rw [if_neg h18]
      by_cases h20 : a = SBase + 20
      · subst h20; simp
      · rw [if_neg h20, dif_neg (by omega)]
  have hevL' : evalCount p prog fuel { st with pc := pcW, regs := regs0 } =
      ∑ suf : Fin aw → Bool, val fun j =>
        if h : j.1 < aw - aw then Fin.elim0 ⟨j.1, by omega⟩ else suf ⟨j.1 - (aw - aw), by omega⟩ := by
    convert hevL using 1; congr 1; congr 1; funext a
    by_cases h18 : a = SBase + 18
    · subst h18; simp [hmOff]
    · rw [if_neg h18]
      by_cases h20 : a = SBase + 20
      · subst h20; simp
      · rw [if_neg h20, dif_neg (by omega)]
  refine ⟨hhL', ?_⟩
  rw [hevL']
  exact Finset.sum_congr rfl fun bits _ => congrArg val (funext fun j => by simp)

/-- Phase 3b outer loop (`pc3b .. pc3c - 1`): guesses `ζ : (b : Fin numOuter) → Fin (outerW b) → Bool`,
storing `ζOff[b] = outerWordOff w outerW b` at `SBase + 32 + b` and packed words at `ζBufBase + ζOff[b] + s`. -/
private lemma phase3b_spec (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pc3b pc3c SBase memBound numOuter outerWPtr ζBufBase : ℕ}
    (outerW : Fin numOuter → ℕ)
    (hAtH : progAt prog pc3b (phase3bHeadProg pc3b pc3c))
    (hAtW1 : progAt prog (pc3b + 22) (phase3bWord1Prog (pc3b + 22)))
    (hAtW2 : progAt prog (pc3b + 51) (phase3bWord2Prog pc3b (pc3b + 22)))
    (hOutEnd : outerWPtr + numOuter ≤ memBound)
    (hDisj1 : memBound + 19 ≤ SBase)
    (hZB : ζBufBase = SBase + 32 + numOuter)
    (hBound : ζBufBase + ∑ b : Fin numOuter, outerW b < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmNO : st.mem (SBase + 2) = BitVec.ofNat w numOuter)
    (hmOWP : st.mem (SBase + 3) = BitVec.ofNat w outerWPtr)
    (hmZB : st.mem (SBase + 5) = BitVec.ofNat w ζBufBase)
    (hmB0 : st.mem (SBase + 16) = BitVec.ofNat w 0)
    (hmOff0 : st.mem (SBase + 18) = BitVec.ofNat w 0)
    (hmOW : ∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b))
    (regs0 : Fin 8 → BitVec w) (hr7 : regs0 7 = BitVec.ofNat w SBase)
    (remFuel : ℕ) (val : ((b : Fin numOuter) → Fin (outerW b) → Bool) → ZMod p)
    (hCont : ∀ (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
      (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase →
      mem' (SBase + 18) = BitVec.ofNat w (outerWordOff w outerW numOuter) →
      (∀ b : Fin numOuter, mem' (SBase + 32 + b.1) = BitVec.ofNat w (outerWordOff w outerW b.1)) →
      (∀ (b : Fin numOuter) (s : Fin (outerNumWords w outerW b)),
        mem' (ζBufBase + outerWordOff w outerW b.1 + s.1) = sliceWord (ζ b) s.1) →
      (∀ a, a ≠ SBase + 16 → a ≠ SBase + 18 → a ≠ SBase + 20 →
        ¬ (SBase + 32 ≤ a ∧ a < ζBufBase + outerWordOff w outerW numOuter) → mem' a = st.mem a) →
      let stC : RAMState w := { st with pc := pc3c, regs := regs, mem := mem' }
      haltsWithin prog remFuel stC ∧ evalCount p prog remFuel stC = val ζ)
    (fuel : ℕ) (hfuel : 40 * numOuter + 50 * (∑ b : Fin numOuter, outerW b) + 12 + remFuel ≤ fuel) :
    haltsWithin prog fuel { st with pc := pc3b, regs := regs0 } ∧
    evalCount p prog fuel { st with pc := pc3b, regs := regs0 } =
      ∑ ζ : (b : Fin numOuter) → Fin (outerW b) → Bool, val ζ := by
  have hAtLV16 : progAt prog pc3b (loadVar 0 16) :=
    by simpa using flatSubAt hAtH (off := 0) (loadVar 0 16) (by simp [phase3bHeadProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtLV2 : progAt prog (pc3b + 3) (loadVar 1 2) :=
    flatSubAt hAtH (off := 3) (loadVar 1 2) (by simp [phase3bHeadProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hgBrB : prog[pc3b + 6]? = some (.branchLt 0 1 (pc3b + 10)) := progAt_getElem? hAtH (by simp [phase3bHeadProg]) _ rfl
  have hAtJExit : progAt prog (pc3b + 7) (jmp pc3c) :=
    flatSubAt hAtH (off := 7) (jmp pc3c) (by simp [phase3bHeadProg, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  have hAtLV18 : progAt prog (pc3b + 10) (loadVar 1 18) :=
    flatSubAt hAtH (off := 10) (loadVar 1 18) (by simp [phase3bHeadProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  let stOffSeq : RAMProgram := [.loadImm 2 32, .add 2 7 2, .add 2 2 0, .storeMem 2 1]
  have hAtStOff : progAt prog (pc3b + 13) stOffSeq :=
    flatSubAt hAtH (off := 13) stOffSeq (by simp [phase3bHeadProg, stOffSeq]) (fun i hi => by simp [stOffSeq] at hi; interval_cases i <;> rfl)
  have hAtLV3 : progAt prog (pc3b + 17) (loadVar 2 3) :=
    flatSubAt hAtH (off := 17) (loadVar 2 3) (by simp [phase3bHeadProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtLdAW : progAt prog (pc3b + 20) [.add 2 2 0, .loadMem 1 2] :=
    flatSubAt hAtH (off := 20) [.add 2 2 0, .loadMem 1 2] (by simp [phase3bHeadProg]) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hAtLV16b : progAt prog (pc3b + 73) (loadVar 0 16) :=
    by simpa [add_assoc] using flatSubAt hAtW2 (off := 22) (loadVar 0 16) (by simp [phase3bWord2Prog, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtIncB : progAt prog (pc3b + 76) [.loadImm 1 1, .add 0 0 1] :=
    by simpa [add_assoc] using flatSubAt hAtW2 (off := 25) [.loadImm 1 1, .add 0 0 1] (by simp [phase3bWord2Prog]) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hAtSV16 : progAt prog (pc3b + 78) (storeVar 16 0) :=
    by simpa [add_assoc] using flatSubAt hAtW2 (off := 27) (storeVar 16 0) (by simp [phase3bWord2Prog, storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl)
  have hAtJBack : progAt prog (pc3b + 81) (jmp pc3b) :=
    by simpa [add_assoc] using flatSubAt hAtW2 (off := 30) (jmp pc3b) (by simp [phase3bWord2Prog, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  -- Induction on remaining bundles `rem` (`b + rem = numOuter`)
  have hloop : ∀ (rem b : ℕ) (hbr : b + rem = numOuter)
      (pref : (k : Fin b) → Fin (outerW ⟨k.1, by omega⟩) → Bool)
      (regs : Fin 8 → BitVec w) (mem : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase →
      mem (SBase + 16) = BitVec.ofNat w b →
      mem (SBase + 18) = BitVec.ofNat w (outerWordOff w outerW b) →
      (∀ k : Fin b, mem (SBase + 32 + k.1) = BitVec.ofNat w (outerWordOff w outerW k.1)) →
      (∀ (k : Fin b) (s : Fin (outerNumWords w outerW ⟨k.1, by omega⟩)),
        mem (ζBufBase + outerWordOff w outerW k.1 + s.1) = sliceWord (pref k) s.1) →
      (∀ a, a ≠ SBase + 16 → a ≠ SBase + 18 → a ≠ SBase + 20 →
        ¬ (SBase + 32 ≤ a ∧ a < ζBufBase + outerWordOff w outerW b) → mem a = st.mem a) →
      ∀ f, 40 * rem + 50 * (∑ k : Fin rem, outerW ⟨b + k.1, by omega⟩) + 12 + remFuel ≤ f →
        let stL : RAMState w := { st with pc := pc3b, regs := regs, mem := mem }
        haltsWithin prog f stL ∧
        evalCount p prog f stL =
          ∑ suf : (k : Fin rem) → Fin (outerW ⟨b + k.1, by omega⟩) → Bool,
            val fun j =>
              if h : j.1 < b then pref ⟨j.1, h⟩
              else suf ⟨j.1 - b, by omega⟩ ∘ (finCongr (by congr 1; ext; dsimp only; omega)) := by
    intro rem
    induction rem with
    | zero =>
      intro b hbr pref regs mem hr7' hm16 hm18 hmZOff hmZBuf hmPres
      dsimp only
      intro f hf
      have hbE : b = numOuter := by omega
      have hNO_lt : numOuter < 2 ^ w := by omega
      have d1 := detExec_loadVar (dst := 0) (idx := 16) (SBase := SBase) (by decide) (by decide)
        hAtLV16 { st with pc := pc3b, regs := regs, mem := mem } rfl hh hr7' (by omega)
      let r1 := Function.update (Function.update regs 6 (BitVec.ofNat w (SBase + 16))) 0 (BitVec.ofNat w b)
      have hr1_7 : r1 7 = BitVec.ofNat w SBase := by simp [r1, hr7']
      have d2 := detExec_loadVar (dst := 1) (idx := 2) (SBase := SBase) (by decide) (by decide)
        hAtLV2 { st with pc := pc3b + 3, regs := r1, mem := mem } rfl hh hr1_7 (by omega)
      have hm2' : mem (SBase + 2) = BitVec.ofNat w numOuter := by
        rw [hmPres _ (by omega) (by omega) (by omega) (by omega)]; exact hmNO
      let r2 := Function.update (Function.update r1 6 (BitVec.ofNat w (SBase + 2))) 1 (BitVec.ofNat w numOuter)
      have d3 : DetExec prog 1 { st with pc := pc3b + 6, regs := r2, mem := mem }
          { st with pc := pc3b + 7, regs := r2, mem := mem } := by
        have hge : ¬ (r2 0).toNat < (r2 1).toNat := by simp [r2, r1, hbE]
        simpa [add_assoc] using detExec_branchLt_false (st := { st with pc := pc3b + 6, regs := r2, mem := mem }) hh hgBrB hge
      have d4 := detExec_jmp (by omega) hAtJExit { st with pc := pc3b + 7, regs := r2, mem := mem } rfl hh
      let rFin := Function.update (Function.update r2 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)
      let ζFin : (j : Fin numOuter) → Fin (outerW j) → Bool := fun j => pref ⟨j.1, by omega⟩
      obtain ⟨hhC, hevC⟩ := hCont ζFin rFin mem (by simp [rFin, r2, hr1_7])
        (by have hO : outerWordOff w outerW b = outerWordOff w outerW numOuter := congrArg (outerWordOff w outerW) hbE; rwa [← hO])
        (fun j => hmZOff ⟨j.1, by omega⟩) (fun j s => hmZBuf ⟨j.1, by omega⟩ s)
        (fun a h16 h18 h20 hbuf => hmPres a h16 h18 h20 (by
          have hO : outerWordOff w outerW b = outerWordOff w outerW numOuter := congrArg (outerWordOff w outerW) hbE
          rwa [hO]))
      have dAll : DetExec prog 10 { st with pc := pc3b, regs := regs, mem := mem }
          { st with pc := pc3c, regs := rFin, mem := mem } := by
        have h1 : DetExec prog 3 { st with pc := pc3b, regs := regs, mem := mem } { st with pc := pc3b + 3, regs := r1, mem := mem } := by
          simpa [r1, hm16] using d1
        have h2 : DetExec prog 3 { st with pc := pc3b + 3, regs := r1, mem := mem } { st with pc := pc3b + 6, regs := r2, mem := mem } := by
          simpa [r2, hm2', add_assoc] using d2
        exact ((h1.trans h2).trans d3).trans (by simpa [rFin] using d4)
      refine ⟨dAll.haltsWithin (by omega) (haltsWithin_mono prog (by omega) hhC), ?_⟩
      rw [dAll.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p prog hhC (by omega), hevC]
      rw [Finset.univ_unique, Finset.sum_singleton]
      congr 1; funext j; simp [ζFin, show j.1 < b by omega]
    | succ rem ih =>
      intro b hbr pref regs mem hr7' hm16 hm18 hmZOff hmZBuf hmPres
      dsimp only
      intro f hf
      let bf : Fin numOuter := ⟨b, by omega⟩
      let aw : ℕ := outerW bf
      let startOff : ℕ := outerWordOff w outerW b
      have hOffLe : startOff + outerNumWords w outerW bf ≤ ∑ j : Fin numOuter, outerW j := by
        rw [← outerWordOff_succ w outerW b (by omega)]
        exact outerWordOff_le_sum w (by omega) outerW (b + 1)
      have haw_le_sum : aw ≤ ∑ j : Fin numOuter, outerW j :=
        Finset.single_le_sum (f := outerW) (fun _ _ => Nat.zero_le _) (Finset.mem_univ bf)
      -- Steps 1..7: `phase3bHeadProg` (`pc3b .. pc3b + 21`, 22 steps)
      have d1 := detExec_loadVar (dst := 0) (idx := 16) (SBase := SBase) (by decide) (by decide)
        hAtLV16 { st with pc := pc3b, regs := regs, mem := mem } rfl hh hr7' (by omega)
      let r1 := Function.update (Function.update regs 6 (BitVec.ofNat w (SBase + 16))) 0 (BitVec.ofNat w b)
      have hr1_7 : r1 7 = BitVec.ofNat w SBase := by simp [r1, hr7']
      have d2 := detExec_loadVar (dst := 1) (idx := 2) (SBase := SBase) (by decide) (by decide)
        hAtLV2 { st with pc := pc3b + 3, regs := r1, mem := mem } rfl hh hr1_7 (by omega)
      have hm2' : mem (SBase + 2) = BitVec.ofNat w numOuter := by
        rw [hmPres _ (by omega) (by omega) (by omega) (by omega)]; exact hmNO
      let r2 := Function.update (Function.update r1 6 (BitVec.ofNat w (SBase + 2))) 1 (BitVec.ofNat w numOuter)
      have hr2_7 : r2 7 = BitVec.ofNat w SBase := by simp [r2, hr1_7]
      have d3 : DetExec prog 1 { st with pc := pc3b + 6, regs := r2, mem := mem }
          { st with pc := pc3b + 10, regs := r2, mem := mem } := by
        have hlt : (r2 0).toNat < (r2 1).toNat := by
          simp only [r2, r1, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
            Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
            bv_toNat_ofNat_lt (show b < 2 ^ w by omega), bv_toNat_ofNat_lt (show numOuter < 2 ^ w by omega)]
          omega
        exact detExec_branchLt_true (st := { st with pc := pc3b + 6, regs := r2, mem := mem }) hh hgBrB hlt
      have d4 := detExec_loadVar (dst := 1) (idx := 18) (SBase := SBase) (by decide) (by decide)
        hAtLV18 { st with pc := pc3b + 10, regs := r2, mem := mem } rfl hh hr2_7 (by omega)
      let r4 := Function.update (Function.update r2 6 (BitVec.ofNat w (SBase + 18))) 1 (BitVec.ofNat w startOff)
      have hr4_7 : r4 7 = BitVec.ofNat w SBase := by simp [r4, hr2_7]
      have d5 := detExec_plainSeq stOffSeq hAtStOff
        (by intro i hi; simp [stOffSeq] at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl)
        { st with pc := pc3b + 13, regs := r4, mem := mem } rfl hh
      let s5 := execPlain stOffSeq { st with pc := pc3b + 13, regs := r4, mem := mem }
      have hs5_7 : s5.regs 7 = BitVec.ofNat w SBase := by simp [s5, stOffSeq, execPlain, stepPlain, hr4_7]
      have hs5_0 : s5.regs 0 = BitVec.ofNat w b := by simp [s5, stOffSeq, execPlain, stepPlain, r4, r2, r1]
      let m5 := Function.update mem (SBase + 32 + b) (BitVec.ofNat w startOff)
      have hs5_mem : s5.mem = m5 := by
        simp only [s5, stOffSeq, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, r4, r2, r1, hr7',
          Function.update_self, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 2),
          Function.update_of_ne (by decide : (7 : Fin 8) ≠ 1),
          Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6),
          Function.update_of_ne (by decide : (7 : Fin 8) ≠ 0),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
          Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2),
          bv_ofNat_add, bv_toNat_ofNat_lt (show SBase + 32 + b < 2 ^ w by omega)]
        rfl
      have d6 := detExec_loadVar (dst := 2) (idx := 3) (SBase := SBase) (by decide) (by decide)
        hAtLV3 { st with pc := pc3b + 17, regs := s5.regs, mem := m5 } rfl hh hs5_7 (by omega)
      have hm5_3 : m5 (SBase + 3) = BitVec.ofNat w outerWPtr := by
        dsimp only [m5]; rw [Function.update_of_ne (by omega), hmPres _ (by omega) (by omega) (by omega) (by omega)]; exact hmOWP
      let r6 := Function.update (Function.update s5.regs 6 (BitVec.ofNat w (SBase + 3))) 2 (BitVec.ofNat w outerWPtr)
      have hr6_7 : r6 7 = BitVec.ofNat w SBase := by simp [r6, hs5_7]
      have d7 := detExec_plainSeq [.add 2 2 0, .loadMem 1 2] hAtLdAW
        (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
        { st with pc := pc3b + 20, regs := r6, mem := m5 } rfl hh
      let s7 := execPlain [.add 2 2 0, .loadMem 1 2] { st with pc := pc3b + 20, regs := r6, mem := m5 }
      have hm5_ow : m5 (outerWPtr + b) = BitVec.ofNat w aw := by
        dsimp only [m5]; rw [Function.update_of_ne (by omega), hmPres _ (by omega) (by omega) (by omega) (by omega)]
        exact hmOW bf
      have hs7_1 : s7.regs 1 = BitVec.ofNat w aw := by
        simp only [s7, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, r6, hs5_0,
          Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
          bv_ofNat_add, bv_toNat_ofNat_lt (show outerWPtr + b < 2 ^ w by omega), hm5_ow]
      have hs7_7 : s7.regs 7 = BitVec.ofNat w SBase := by simp [s7, execPlain, stepPlain, hr6_7]
      have dHead : DetExec prog 19 { st with pc := pc3b, regs := regs, mem := mem }
          { st with pc := pc3b + 22, regs := s7.regs, mem := m5 } := by
        have h1 : DetExec prog 3 { st with pc := pc3b, regs := regs, mem := mem } { st with pc := pc3b + 3, regs := r1, mem := mem } := by
          simpa [r1, hm16] using d1
        have h2 : DetExec prog 3 { st with pc := pc3b + 3, regs := r1, mem := mem } { st with pc := pc3b + 6, regs := r2, mem := mem } := by
          simpa [r2, hm2', add_assoc] using d2
        have h4 : DetExec prog 3 { st with pc := pc3b + 10, regs := r2, mem := mem } { st with pc := pc3b + 13, regs := r4, mem := mem } := by
          simpa [r4, hm18, add_assoc] using d4
        have h5 : DetExec prog 4 { st with pc := pc3b + 13, regs := r4, mem := mem } { st with pc := pc3b + 17, regs := s5.regs, mem := m5 } := by
          have hseq : execPlain stOffSeq { st with pc := pc3b + 13, regs := r4, mem := mem } =
              { st with pc := pc3b + 17, regs := s5.regs, mem := m5 } := by
            change s5 = _; rw [← hs5_mem]; cases st; simp [s5, stOffSeq, execPlain, stepPlain]
          simpa [stOffSeq, hseq] using d5
        have h6 : DetExec prog 3 { st with pc := pc3b + 17, regs := s5.regs, mem := m5 } { st with pc := pc3b + 20, regs := r6, mem := m5 } := by
          simpa [r6, hm5_3, add_assoc] using d6
        have h7 : DetExec prog 2 { st with pc := pc3b + 20, regs := r6, mem := m5 } { st with pc := pc3b + 22, regs := s7.regs, mem := m5 } := by
          have hseq : execPlain [.add 2 2 0, .loadMem 1 2] { st with pc := pc3b + 20, regs := r6, mem := m5 } =
              { st with pc := pc3b + 22, regs := s7.regs, mem := m5 } := by
            cases st; simp [s7, execPlain, stepPlain]
          simpa [hseq] using d7
        exact (((((h1.trans h2).trans d3).trans h4).trans h5).trans h6).trans h7
      -- Step 8: `phase3b_wordLoop` for bundle `b`
      have hsumSplit : (∑ k : Fin (rem + 1), outerW ⟨b + k.1, by omega⟩) =
          aw + ∑ k : Fin rem, outerW ⟨b + 1 + k.1, by omega⟩ := by
        rw [Fin.sum_univ_succ]; congr 1
        · refine Finset.sum_congr rfl fun k _ => congrArg outerW (Fin.ext (by simp [Fin.val_succ]; omega))
      have hWord := phase3b_wordLoop (SBase := SBase) (memBound := memBound) (ζBufBase := ζBufBase)
        (startOff := startOff) (aw := aw) p hw hAtW1 (by simpa [add_assoc] using hAtW2)
        hDisj1 (by omega) (by show ζBufBase + startOff + outerNumWords w outerW bf < 2 ^ w; omega)
        (by omega) { st with mem := m5 } hh
        (by dsimp only [m5]; rw [Function.update_of_ne (by omega), hmPres _ (by omega) (by omega) (by omega) (by omega)]; exact hmB)
        (by dsimp only [m5]; rw [Function.update_of_ne (by omega), hmPres _ (by omega) (by omega) (by omega) (by omega)]; exact hmW)
        (by dsimp only [m5]; rw [Function.update_of_ne (by omega), hmPres _ (by omega) (by omega) (by omega) (by omega)]; exact hmZB)
        (by dsimp only [m5]; rw [Function.update_of_ne (by omega)]; exact hm18)
        s7.regs hs7_1 hs7_7
        (40 * rem + 50 * (∑ k : Fin rem, outerW ⟨b + 1 + k.1, by omega⟩) + 23 + remFuel)
        (fun bits =>
          let pref' : (k : Fin (b + 1)) → Fin (outerW ⟨k.1, by omega⟩) → Bool := fun k =>
            if h : k.1 < b then pref ⟨k.1, h⟩
            else bits ∘ finCongr (congrArg outerW (Fin.ext (by dsimp only [bf]; omega)))
          ∑ suf : (k : Fin rem) → Fin (outerW ⟨b + 1 + k.1, by omega⟩) → Bool,
            val fun j =>
              if h : j.1 < b + 1 then pref' ⟨j.1, h⟩
              else suf ⟨j.1 - (b + 1), by omega⟩ ∘ (finCongr (by congr 1; ext; dsimp only; omega)))
        (fun bits rW hrW7 => by
          dsimp only
          let numW := outerNumWords w outerW bf
          let mW : ℕ → BitVec w := fun a =>
            if a = SBase + 18 then BitVec.ofNat w (startOff + numW)
            else if a = SBase + 20 then if numW = 0 then m5 (SBase + 20) else BitVec.ofNat w 0
            else if h : ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + numW then
              sliceWord bits (a - (ζBufBase + startOff))
            else m5 a
          let pref' : (k : Fin (b + 1)) → Fin (outerW ⟨k.1, by omega⟩) → Bool := fun k =>
            if h : k.1 < b then pref ⟨k.1, h⟩
            else bits ∘ finCongr (congrArg outerW (Fin.ext (by dsimp only [bf]; omega)))
          -- Execute `nextB` (`pc3b + 73 .. pc3b + 83`, 11 steps)
          have dN1 := detExec_loadVar (dst := 0) (idx := 16) (SBase := SBase) (by decide) (by decide)
            hAtLV16b { st with pc := pc3b + 73, regs := rW, mem := mW } rfl hh hrW7 (by omega)
          have hmW16 : mW (SBase + 16) = BitVec.ofNat w b := by
            dsimp only [mW, m5]; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), Function.update_of_ne (by omega)]; exact hm16
          let rN1 := Function.update (Function.update rW 6 (BitVec.ofNat w (SBase + 16))) 0 (BitVec.ofNat w b)
          have hrN1_7 : rN1 7 = BitVec.ofNat w SBase := by simp [rN1, hrW7]
          have dN2 := detExec_plainSeq [.loadImm 1 1, .add 0 0 1] hAtIncB
            (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
            { st with pc := pc3b + 76, regs := rN1, mem := mW } rfl hh
          let sN2 := execPlain [.loadImm 1 1, .add 0 0 1] { st with pc := pc3b + 76, regs := rN1, mem := mW }
          have hsN2_7 : sN2.regs 7 = BitVec.ofNat w SBase := by simp [sN2, execPlain, stepPlain, hrN1_7]
          have hsN2_0 : sN2.regs 0 = BitVec.ofNat w (b + 1) := by simp [sN2, execPlain, stepPlain, rN1, bv_ofNat_add]
          have dN3 := detExec_storeVar (src := 0) (idx := 16) (SBase := SBase) (by decide)
            hAtSV16 { st with pc := pc3b + 78, regs := sN2.regs, mem := mW } rfl hh hsN2_7 (by omega)
          let rN3 := Function.update sN2.regs 6 (BitVec.ofNat w (SBase + 16))
          have hrN3_7 : rN3 7 = BitVec.ofNat w SBase := by simp [rN3, hsN2_7]
          let mN3 := Function.update mW (SBase + 16) (BitVec.ofNat w (b + 1))
          have dN4 := detExec_jmp (by omega) hAtJBack { st with pc := pc3b + 81, regs := rN3, mem := mN3 } rfl hh
          let rNext := Function.update (Function.update rN3 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)
          have dNAll : DetExec prog 11 { st with pc := pc3b + 73, regs := rW, mem := mW }
              { st with pc := pc3b, regs := rNext, mem := mN3 } := by
            have h1 : DetExec prog 3 { st with pc := pc3b + 73, regs := rW, mem := mW } { st with pc := pc3b + 76, regs := rN1, mem := mW } := by
              simpa [rN1, hmW16, add_assoc] using dN1
            have h2 : DetExec prog 2 { st with pc := pc3b + 76, regs := rN1, mem := mW } { st with pc := pc3b + 78, regs := sN2.regs, mem := mW } := by
              have hseq : execPlain [.loadImm 1 1, .add 0 0 1] { st with pc := pc3b + 76, regs := rN1, mem := mW } =
                  { st with pc := pc3b + 78, regs := sN2.regs, mem := mW } := by
                cases st; simp [sN2, execPlain, stepPlain]
              simpa [hseq] using dN2
            have h3 : DetExec prog 3 { st with pc := pc3b + 78, regs := sN2.regs, mem := mW } { st with pc := pc3b + 81, regs := rN3, mem := mN3 } := by
              simpa [rN3, mN3, hsN2_0, add_assoc] using dN3
            exact ((h1.trans h2).trans h3).trans (by simpa [rNext] using dN4)
          have hOffSucc : outerWordOff w outerW (b + 1) = startOff + numW := outerWordOff_succ w outerW b (by omega)
          obtain ⟨hh_ih, hev_ih⟩ := ih (b + 1) (by omega) pref' rNext mN3
            (by simp [rNext, hrN3_7])
            (by simp [mN3])
            (by dsimp only [mN3, mW]; rw [Function.update_of_ne (by omega), if_pos rfl, hOffSucc])
            (fun k => by
              dsimp only [mN3, mW, m5]
              rw [Function.update_of_ne (by omega), if_neg (by omega), if_neg (by omega), dif_neg (by omega)]
              by_cases hk : k.1 < b
              · rw [Function.update_of_ne (by omega)]; exact hmZOff ⟨k.1, hk⟩
              · have hkb : k.1 = b := by omega
                rw [hkb, Function.update_self])
            (fun k s => by
              dsimp only [mN3, mW, m5]
              rw [Function.update_of_ne (by omega), if_neg (by omega), if_neg (by omega)]
              by_cases hk : k.1 < b
              · have hOffLt : outerWordOff w outerW k.1 + s.1 < startOff := by
                  have h1 : outerWordOff w outerW (k.1 + 1) ≤ outerWordOff w outerW b := by
                    unfold outerWordOff; refine Finset.sum_le_sum fun i _ => ?_
                    split_ifs <;> omega
                  rw [outerWordOff_succ w outerW k.1 (by omega)] at h1
                  have hs := s.2; dsimp only [outerNumWords] at hs h1; omega
                rw [dif_neg (by omega), Function.update_of_ne (by omega)]
                simpa [pref', hk] using hmZBuf ⟨k.1, hk⟩ s
              · have hkb : k.1 = b := by omega
                have hEqK : (⟨k.1, by omega⟩ : Fin numOuter) = bf := Fin.ext hkb
                have hOffK : outerWordOff w outerW k.1 = startOff := congrArg (outerWordOff w outerW) hkb
                have hNumK : outerNumWords w outerW ⟨k.1, by omega⟩ = numW := congrArg (outerNumWords w outerW) hEqK
                have hhs : s.1 < numW := by rw [← hNumK]; exact s.2
                rw [dif_pos (by rw [hOffK]; omega)]
                have hsub : ζBufBase + outerWordOff w outerW k.1 + s.1 - (ζBufBase + startOff) = s.1 := by rw [hOffK]; omega
                rw [hsub]
                have hprefB : pref' k = bits ∘ finCongr (congrArg outerW hEqK) := by
                  dsimp only [pref']; rw [dif_neg hk]
                rw [hprefB]; unfold sliceWord
                have hEqW : outerW ⟨k.1, by omega⟩ = aw := congrArg outerW hEqK
                refine congrArg (BitVec.ofNat w) ?_
                refine Fintype.sum_equiv (finCongr (by rw [hEqW])) _ _ fun off => by
                  simp only [Fin.val_cast, Function.comp_apply, finCongr_apply]
                  by_cases h1 : s.1 * w + off.1 < aw
                  · rw [dif_pos h1, dif_pos (by omega)]; rfl
                  · rw [dif_neg h1, dif_neg (by omega)])
            (fun a h16 h18 h20 hbuf => by
              dsimp only [mN3, mW, m5]
              rw [Function.update_of_ne h16, if_neg h18, if_neg h20,
                  dif_neg (by show ¬ (ζBufBase + startOff ≤ a ∧ a < ζBufBase + startOff + numW); rw [add_assoc, ← hOffSucc]; omega),
                  Function.update_of_ne (by omega)]
              exact hmPres a h16 h18 h20 (by
                have hle : startOff ≤ outerWordOff w outerW (b + 1) := by rw [hOffSucc]; omega
                omega))
            (40 * rem + 50 * (∑ k : Fin rem, outerW ⟨b + 1 + k.1, by omega⟩) + 12 + remFuel) (by omega)
          have dNAll' : DetExec prog 11 { st with pc := pc3b + 22 + 51, regs := rW, mem := mW }
              { st with pc := pc3b, regs := rNext, mem := mN3 } := by
            simpa [add_assoc] using dNAll
          change haltsWithin prog _ { st with pc := pc3b + 22 + 51, regs := rW, mem := mW } ∧
            evalCount p prog _ { st with pc := pc3b + 22 + 51, regs := rW, mem := mW } = _
          refine ⟨dNAll'.haltsWithin (by omega) (haltsWithin_mono prog (by omega) hh_ih), ?_⟩
          rw [dNAll'.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p prog hh_ih (by omega), hev_ih])
        (f - 19) (by omega)
      refine ⟨dHead.haltsWithin (by omega) (by simpa [add_assoc] using hWord.1), ?_⟩
      rw [dHead.evalCount_eq p (by omega)]
      have hWordEq : evalCount p prog (f - 19) { st with pc := pc3b + 22, regs := s7.regs, mem := m5 } = _ := hWord.2
      rw [hWordEq]
      -- Recombine `∑ bits : Fin (outerW bf) → Bool, ∑ suf : (k : Fin rem) → ...`
      let eB : ((k : Fin (rem + 1)) → Fin (outerW ⟨b + k.1, by omega⟩) → Bool) ≃
          (Fin aw → Bool) × ((k : Fin rem) → Fin (outerW ⟨b + 1 + k.1, by omega⟩) → Bool) :=
        { toFun := fun g =>
            (g 0 ∘ finCongr (congrArg outerW (Fin.ext (by simp [bf]))),
             fun k => g k.succ ∘ finCongr (congrArg outerW (Fin.ext (by simp [Fin.val_succ]; omega))))
          invFun := fun pr k =>
            Fin.cases (motive := fun k : Fin (rem + 1) => Fin (outerW ⟨b + k.1, by omega⟩) → Bool)
              (pr.1 ∘ finCongr (congrArg outerW (Fin.ext (by simp [bf]))))
              (fun k' => pr.2 k' ∘ finCongr (congrArg outerW (Fin.ext (by simp [Fin.val_succ]; omega)))) k
          left_inv := fun g => funext fun k => by
            cases k using Fin.cases with
            | zero => funext x; simp only [Fin.cases_zero, Function.comp_apply, finCongr_apply]; exact congrArg (g 0) (Fin.ext rfl)
            | succ k' => funext x; simp only [Fin.cases_succ, Function.comp_apply, finCongr_apply]; exact congrArg (g k'.succ) (Fin.ext rfl)
          right_inv := fun pr => Prod.ext
            (funext fun x => by simp only [Fin.cases_zero, Function.comp_apply, finCongr_apply]; exact congrArg pr.1 (Fin.ext rfl))
            (funext fun k' => funext fun x => by simp only [Fin.cases_succ, Function.comp_apply, finCongr_apply]; exact congrArg (pr.2 k') (Fin.ext rfl)) }
      have hEvalCongr : ∀ (g : (k : Fin (rem + 1)) → Fin (outerW ⟨b + k.1, by omega⟩) → Bool)
          (u₁ u₂ : Fin (rem + 1)) (hu : u₁ = u₂) (j : Fin numOuter)
          (h1 : j.1 = b + u₁.1) (h2 : j.1 = b + u₂.1) (x : Fin (outerW j)),
          g u₁ (finCongr (congrArg outerW (Fin.ext h1)) x) =
          g u₂ (finCongr (congrArg outerW (Fin.ext h2)) x) := fun g u₁ u₂ hu => by
        subst hu; intro j h1 h2 x; rfl
      symm
      rw [Fintype.sum_equiv eB _
        (fun pr : (Fin aw → Bool) × ((k : Fin rem) → Fin (outerW ⟨b + 1 + k.1, by omega⟩) → Bool) =>
          val fun j =>
            if h : j.1 < b then pref ⟨j.1, h⟩
            else if h2 : j.1 = b then pr.1 ∘ finCongr (congrArg outerW (Fin.ext h2))
            else pr.2 ⟨j.1 - (b + 1), by omega⟩ ∘ finCongr (congrArg outerW (Fin.ext (by dsimp only; omega))))
        (fun g => congrArg val (funext fun j => by
          dsimp only [eB, Equiv.coe_fn_mk]
          by_cases h1 : j.1 < b
          · simp [h1]
          · by_cases h2 : j.1 = b
            · simp only [dif_neg h1, dif_pos h2]
              funext x; dsimp only [Function.comp_apply]
              exact hEvalCongr g ⟨j.1 - b, by omega⟩ 0 (Fin.ext (by simp [h2])) j (by dsimp only; omega) (by simp [h2]) x
            · simp only [dif_neg h1, dif_neg h2]
              funext x; dsimp only [Function.comp_apply]
              exact hEvalCongr g ⟨j.1 - b, by omega⟩ (⟨j.1 - (b + 1), by omega⟩ : Fin rem).succ
                (Fin.ext (by simp [Fin.val_succ]; omega)) j (by dsimp only; omega) (by simp [Fin.val_succ]; omega) x))]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bits _ => Finset.sum_congr rfl fun suf _ =>
        congrArg val (funext fun j => by
          by_cases h1 : j.1 < b
          · simp [h1, show j.1 < b + 1 by omega]
          · by_cases h2 : j.1 = b
            · simp [h1, h2, show j.1 < b + 1 by omega]
            · simp [h1, h2, show ¬ (j.1 < b + 1) by omega])
  have hsum0 : (∑ k : Fin numOuter, outerW ⟨0 + k.1, by omega⟩) = ∑ b : Fin numOuter, outerW b :=
    Finset.sum_congr rfl fun k _ => congrArg outerW (Fin.ext (Nat.zero_add k.1))
  obtain ⟨hhL, hevL⟩ := hloop numOuter 0 (by omega) (fun k => Fin.elim0 k) regs0 st.mem hr7 hmB0
    (by rw [outerWordOff_zero]; exact hmOff0) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    (fun a _ _ _ _ => rfl) fuel (by rw [hsum0]; exact hfuel)
  refine ⟨hhL, ?_⟩
  rw [hevL]
  let e0 : ((k : Fin numOuter) → Fin (outerW ⟨0 + k.1, by omega⟩) → Bool) ≃
      ((b : Fin numOuter) → Fin (outerW b) → Bool) :=
    { toFun := fun g b => g b ∘ finCongr (congrArg outerW (Fin.ext (Nat.zero_add b.1).symm))
      invFun := fun ζ k => ζ k ∘ finCongr (congrArg outerW (Fin.ext (Nat.zero_add k.1)))
      left_inv := fun g => funext fun k => funext fun x => congrArg (g k) (Fin.ext rfl)
      right_inv := fun ζ => funext fun b => funext fun x => congrArg (ζ b) (Fin.ext rfl) }
  exact Fintype.sum_equiv e0 _ val fun g => congrArg val (funext fun j => by
    simp only [Nat.not_lt_zero, dite_false, Nat.sub_zero, e0, Equiv.coe_fn_mk])

/-- Full Phase 3 specification (`pc3 .. pc3 + 185`, exiting to `pc3 + 186`):
recovers `memBound` & `SBase`, loads `(H3)` pointers, guesses packed `ζ`, computes `batchBufBase` & `edgeBufBase`,
zeroes `batchBuf[0 .. nExt - 1]`, and initializes `acc := 1, slot := 0, curPkts := 0, c := 0, chunkBase := bitPos := batchBufBase`. -/
private lemma phase3_spec (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (hw : 4 ≤ w)
    {findAnchorProg zeroLoopProg : ℕ → RAMProgram}
    (hFALen : ∀ pc, (findAnchorProg pc).length = 8)
    (hFASpec : ∀ {prog : RAMProgram} {pc₀ : ℕ}, progAt prog pc₀ (findAnchorProg pc₀) →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        ∃ regs' : Fin 8 → BitVec w,
          (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
          regs' 0 = BitVec.ofNat w (2 ^ (w - 1)) ∧
          DetExec prog (4 * w + 2) st { st with pc := pc₀ + 8, regs := regs' })
    (hZLLen : ∀ pc, (zeroLoopProg pc).length = 8)
    (hZLSpec : ∀ {prog : RAMProgram} {pc₀ dst n : ℕ}, progAt prog pc₀ (zeroLoopProg pc₀) →
      dst + n < 2 ^ w →
      ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
        st.regs 0 = BitVec.ofNat w dst → st.regs 1 = BitVec.ofNat w n →
        ∃ regs' : Fin 8 → BitVec w,
          (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
          DetExec prog (5 * n + 4) st
            { st with pc := pc₀ + 8, regs := regs', mem := fun a => if dst ≤ a ∧ a < dst + n then 0 else st.mem a })
    {prog : RAMProgram} {pc3 memBound SBase outPtr numCells numOuter outerWPtr cellRecPtr nExt : ℕ}
    (outerW : Fin numOuter → ℕ)
    (hAt : progAt prog pc3 (phase3Prog findAnchorProg zeroLoopProg pc3))
    (hOutPtr : outPtr + 6 ≤ memBound) (hOWP : outerWPtr + numOuter ≤ memBound)
    (hDisj1 : memBound + 19 ≤ SBase)
    (hBound : SBase + 32 + numOuter + (∑ b : Fin numOuter, outerW b) + nExt < 2 ^ (w - 1))
    (st : RAMState w) (hpc : st.pc = pc3) (hh : st.halted = false)
    (hmAnc : st.mem (2 ^ (w - 1)) = BitVec.ofNat w memBound)
    (hmSB : st.mem (memBound + 16) = BitVec.ofNat w SBase)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmNExt : st.mem (memBound + 17) = BitVec.ofNat w nExt)
    (hm0 : st.mem 0 = BitVec.ofNat w outPtr)
    (hmNC : st.mem (outPtr + 0) = BitVec.ofNat w numCells)
    (hmNO : st.mem (outPtr + 1) = BitVec.ofNat w numOuter)
    (hmOWP : st.mem (outPtr + 4) = BitVec.ofNat w outerWPtr)
    (hmCRP : st.mem (outPtr + 5) = BitVec.ofNat w cellRecPtr)
    (hmOW : ∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b))
    (remFuel : ℕ) (val : ((b : Fin numOuter) → Fin (outerW b) → Bool) → ZMod p)
    (hCont : ∀ (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
      (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
      let ζBufBase := SBase + 32 + numOuter
      let batchBufBase := ζBufBase + outerWordOff w outerW numOuter
      let edgeBufBase := batchBufBase + nExt
      regs 7 = BitVec.ofNat w SBase →
      mem' (SBase + 0) = BitVec.ofNat w memBound →
      mem' (SBase + 1) = BitVec.ofNat w numCells →
      mem' (SBase + 2) = BitVec.ofNat w numOuter →
      mem' (SBase + 3) = BitVec.ofNat w outerWPtr →
      mem' (SBase + 4) = BitVec.ofNat w cellRecPtr →
      mem' (SBase + 5) = BitVec.ofNat w ζBufBase →
      mem' (SBase + 6) = BitVec.ofNat w batchBufBase →
      mem' (SBase + 7) = BitVec.ofNat w edgeBufBase →
      mem' (SBase + 8) = BitVec.ofNat w 1 →
      mem' (SBase + 9) = BitVec.ofNat w 0 →
      mem' (SBase + 10) = BitVec.ofNat w 0 →
      mem' (SBase + 11) = BitVec.ofNat w batchBufBase →
      mem' (SBase + 12) = BitVec.ofNat w batchBufBase →
      mem' (SBase + 13) = BitVec.ofNat w 0 →
      (∀ b : Fin numOuter, mem' (SBase + 32 + b.1) = BitVec.ofNat w (outerWordOff w outerW b.1)) →
      (∀ (b : Fin numOuter) (s : Fin (outerNumWords w outerW b)),
        mem' (ζBufBase + outerWordOff w outerW b.1 + s.1) = sliceWord (ζ b) s.1) →
      (∀ x : Fin nExt, mem' (batchBufBase + x.1) = 0) →
      (∀ a, a < SBase → mem' a = st.mem a) →
      let stC : RAMState w := { st with pc := pc3 + 186, regs := regs, mem := mem' }
      haltsWithin prog remFuel stC ∧ evalCount p prog remFuel stC = val ζ)
    (fuel : ℕ)
    (hfuel : 4 * w + 40 * numOuter + 50 * (∑ b : Fin numOuter, outerW b) + 5 * nExt + 110 + remFuel ≤ fuel) :
    haltsWithin prog fuel st ∧
    evalCount p prog fuel st = ∑ ζ : (b : Fin numOuter) → Fin (outerW b) → Bool, val ζ := by
  have h2w1 : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hOffTotLe : outerWordOff w outerW numOuter ≤ ∑ b : Fin numOuter, outerW b :=
    outerWordOff_le_sum w (by omega) outerW numOuter
  let ζBufBase := SBase + 32 + numOuter
  let batchBufBase := ζBufBase + outerWordOff w outerW numOuter
  let edgeBufBase := batchBufBase + nExt
  obtain ⟨hAtFA, hAtA1, hAtA2, hAtBH, hAtBW1, hAtBW2, hAtC1, hAtZL, hAtC2⟩ :=
    phase3_split hFALen hZLLen hAt
  -- 1. `findAnchorProg` (`pc3 .. pc3 + 7`)
  obtain ⟨rA, _, hrA0, dFA⟩ := hFASpec hAtFA st hpc hh
  -- 2. `phase3a1Tail` (`pc3 + 8 .. pc3 + 33`) & `phase3a2Prog` (`pc3 + 34 .. pc3 + 52`)
  have dA1 := detExec_plainSeq phase3a1Tail hAtA1
    (by intro i hi; simp [phase3a1Tail] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    { st with pc := pc3 + 8, regs := rA } rfl hh
  let sA1 := execPlain phase3a1Tail { st with pc := pc3 + 8, regs := rA }
  have dA2 := detExec_plainSeq phase3a2Prog hAtA2
    (by intro i hi; simp [phase3a2Prog] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    sA1 (by simp [sA1, phase3a1Tail, execPlain, stepPlain]) (by simp [sA1, phase3a1Tail, execPlain, stepPlain, hh])
  let sA2 := execPlain phase3a2Prog sA1
  have hsA1_props : sA1.regs 7 = BitVec.ofNat w SBase ∧ sA1.regs 0 = BitVec.ofNat w cellRecPtr ∧
      sA1.mem SBase = BitVec.ofNat w memBound ∧
      sA1.mem (SBase + 1) = BitVec.ofNat w numCells ∧
      sA1.mem (SBase + 2) = BitVec.ofNat w numOuter ∧
      sA1.mem (SBase + 3) = BitVec.ofNat w outerWPtr ∧
      (∀ a, a < SBase → sA1.mem a = st.mem a) := by
    have hmemA1 : sA1.mem =
        Function.update
          (Function.update
            (Function.update
              (Function.update st.mem SBase (BitVec.ofNat w memBound))
              (SBase + 1) (BitVec.ofNat w numCells))
            (SBase + 2) (BitVec.ofNat w numOuter))
          (SBase + 3) (BitVec.ofNat w outerWPtr) := by
      simp only [sA1, phase3a1Tail, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, hrA0,
        bv_toNat_ofNat_lt h2w1, hmAnc, bv_ofNat_add,
        bv_toNat_ofNat_lt (show memBound + 16 < 2 ^ w by omega), hmSB,
        bv_toNat_ofNat_lt (show SBase < 2 ^ w by omega),
        bv_toNat_ofNat_lt (show (0 : ℕ) < 2 ^ w by omega),
        Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 3),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 3),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6),
        Function.update_of_ne (show (0 : ℕ) ≠ SBase by omega), hm0,
        bv_toNat_ofNat_lt (show outPtr < 2 ^ w by omega),
        Function.update_of_ne (show outPtr ≠ SBase by omega),
        (show st.mem outPtr = BitVec.ofNat w numCells by simpa using hmNC),
        bv_toNat_ofNat_lt (show SBase + 1 < 2 ^ w by omega),
        bv_toNat_ofNat_lt (show outPtr + 1 < 2 ^ w by omega),
        Function.update_of_ne (show outPtr + 1 ≠ SBase + 1 by omega),
        Function.update_of_ne (show outPtr + 1 ≠ SBase by omega), hmNO,
        bv_toNat_ofNat_lt (show SBase + 2 < 2 ^ w by omega),
        show outPtr + 1 + 3 = outPtr + 4 by omega,
        bv_toNat_ofNat_lt (show outPtr + 4 < 2 ^ w by omega),
        Function.update_of_ne (show outPtr + 4 ≠ SBase + 2 by omega),
        Function.update_of_ne (show outPtr + 4 ≠ SBase + 1 by omega),
        Function.update_of_ne (show outPtr + 4 ≠ SBase by omega), hmOWP,
        bv_toNat_ofNat_lt (show SBase + 3 < 2 ^ w by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [sA1, phase3a1Tail, execPlain, stepPlain, hrA0, bv_toNat_ofNat_lt h2w1, hmAnc,
        bv_ofNat_add, bv_toNat_ofNat_lt (show memBound + 16 < 2 ^ w by omega), hmSB]
    · simp only [sA1, phase3a1Tail, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, hrA0,
        bv_toNat_ofNat_lt h2w1, hmAnc, bv_ofNat_add,
        bv_toNat_ofNat_lt (show memBound + 16 < 2 ^ w by omega), hmSB,
        bv_toNat_ofNat_lt (show SBase < 2 ^ w by omega),
        bv_toNat_ofNat_lt (show (0 : ℕ) < 2 ^ w by omega),
        Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 3),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 3),
        Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6),
        Function.update_of_ne (show (0 : ℕ) ≠ SBase by omega), hm0,
        bv_toNat_ofNat_lt (show outPtr < 2 ^ w by omega),
        bv_toNat_ofNat_lt (show SBase + 1 < 2 ^ w by omega),
        bv_toNat_ofNat_lt (show SBase + 2 < 2 ^ w by omega),
        bv_toNat_ofNat_lt (show SBase + 3 < 2 ^ w by omega),
        show outPtr + 1 + 3 + 1 = outPtr + 5 by omega,
        bv_toNat_ofNat_lt (show outPtr + 5 < 2 ^ w by omega),
        Function.update_of_ne (show outPtr + 5 ≠ SBase + 3 by omega),
        Function.update_of_ne (show outPtr + 5 ≠ SBase + 2 by omega),
        Function.update_of_ne (show outPtr + 5 ≠ SBase + 1 by omega),
        Function.update_of_ne (show outPtr + 5 ≠ SBase by omega), hmCRP]
    · rw [hmemA1]; simp [show SBase ≠ SBase + 3 by omega, show SBase ≠ SBase + 2 by omega, show SBase ≠ SBase + 1 by omega]
    · rw [hmemA1]; simp [show SBase + 1 ≠ SBase + 3 by omega, show SBase + 1 ≠ SBase + 2 by omega]
    · rw [hmemA1]; simp [show SBase + 2 ≠ SBase + 3 by omega]
    · rw [hmemA1]; simp
    · intro a ha; rw [hmemA1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  obtain ⟨hA1_r7, hA1_r0, hA1_m0, hA1_m1, hA1_m2, hA1_m3, hA1_mLt⟩ := hsA1_props
  have hsA2_mem : sA2.mem =
      Function.update
        (Function.update
          (Function.update
            (Function.update sA1.mem (SBase + 4) (BitVec.ofNat w cellRecPtr))
            (SBase + 5) (BitVec.ofNat w ζBufBase))
          (SBase + 16) (BitVec.ofNat w 0))
        (SBase + 18) (BitVec.ofNat w 0) := by
    simp only [sA2, phase3a2Prog, execPlain, List.foldl_cons, List.foldl_nil, stepPlain,
      hA1_r7, hA1_r0, bv_ofNat_add,
      Function.update_self, Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6),
      Function.update_of_ne (by decide : (7 : Fin 8) ≠ 0),
      Function.update_of_ne (by decide : (7 : Fin 8) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
      Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
      bv_toNat_ofNat_lt (show SBase + 4 < 2 ^ w by omega),
      bv_toNat_ofNat_lt (show SBase + 2 < 2 ^ w by omega),
      Function.update_of_ne (show SBase + 2 ≠ SBase + 4 by omega), hA1_m2,
      show SBase + (numOuter + 32) = ζBufBase by omega,
      bv_toNat_ofNat_lt (show SBase + 5 < 2 ^ w by omega),
      bv_toNat_ofNat_lt (show SBase + 16 < 2 ^ w by omega),
      bv_toNat_ofNat_lt (show SBase + 18 < 2 ^ w by omega)]
  have hsA2_r7 : sA2.regs 7 = BitVec.ofNat w SBase := by simp [sA2, phase3a2Prog, execPlain, stepPlain, hA1_r7]
  have hsA2_pc : sA2.pc = pc3 + 53 := by simp [sA2, sA1, phase3a2Prog, phase3a1Tail, execPlain, stepPlain]
  have hsA2_h : sA2.halted = false := by simp [sA2, sA1, phase3a2Prog, phase3a1Tail, execPlain, stepPlain, hh]
  have hsA2_mLt : ∀ a, a < SBase → sA2.mem a = st.mem a := fun a ha => by
    rw [hsA2_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hA1_mLt a ha
  have dPre3 : DetExec prog (4 * w + 47) st { st with pc := pc3 + 53, regs := sA2.regs, mem := sA2.mem } := by
    have hA1' : DetExec prog 26 { st with pc := pc3 + 8, regs := rA } sA1 := by
      rw [show phase3a1Tail.length = 26 from rfl] at dA1; exact dA1
    have hA2' : DetExec prog 19 sA1 { st with pc := pc3 + 53, regs := sA2.regs, mem := sA2.mem } := by
      have hseq : sA2 = { st with pc := pc3 + 53, regs := sA2.regs, mem := sA2.mem } := by
        cases st; simp [sA2, sA1, phase3a2Prog, phase3a1Tail, execPlain, stepPlain]
      rw [show phase3a2Prog.length = 19 from rfl] at dA2
      exact hseq ▸ dA2
    have h := (dFA.trans hA1').trans hA2'
    simpa [show 4 * w + 2 + 26 + 19 = 4 * w + 47 by omega] using h
  -- 3. `phase3b_spec` (`pc3 + 53 .. pc3 + 136`) + `phase3c` (`pc3 + 137 .. pc3 + 185`)
  have hP3b := phase3b_spec p hw outerW hAtBH hAtBW1 hAtBW2 hOWP hDisj1 rfl (by omega)
    { st with mem := sA2.mem } hh
    (by dsimp only; rw [hsA2_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hA1_m0)
    (by dsimp only; rw [hsA2_mLt _ (by omega)]; exact hmW)
    (by dsimp only; rw [hsA2_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hA1_m2)
    (by dsimp only; rw [hsA2_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hA1_m3)
    (by dsimp only; rw [hsA2_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])
    (by dsimp only; rw [hsA2_mem, Function.update_of_ne (by omega), Function.update_self])
    (by dsimp only; rw [hsA2_mem, Function.update_self])
    (fun b => by dsimp only; rw [hsA2_mLt _ (by omega)]; exact hmOW b)
    sA2.regs hsA2_r7
    (5 * nExt + 45 + remFuel) val
    (fun ζ rB mB hrB7 hmB18 hmBZOff hmBZBuf hmBPres => by
      dsimp only
      -- 3c1 (`pc3 + 137 .. pc3 + 154`, 18 steps)
      have dC1 := detExec_plainSeq phase3c1Prog hAtC1
        (by intro i hi; simp [phase3c1Prog] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        { st with pc := pc3 + 137, regs := rB, mem := mB } rfl hh
      let sC1 := execPlain phase3c1Prog { st with pc := pc3 + 137, regs := rB, mem := mB }
      have hmB_0 : mB SBase = BitVec.ofNat w memBound := by
        rw [hmBPres _ (by omega) (by omega) (by omega) (by omega), hsA2_mem,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hA1_m0
      have hmB_5 : mB (SBase + 5) = BitVec.ofNat w ζBufBase := by
        rw [hmBPres _ (by omega) (by omega) (by omega) (by omega), hsA2_mem,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      have hmB_nExt : mB (memBound + 17) = BitVec.ofNat w nExt := by
        rw [hmBPres _ (by omega) (by omega) (by omega) (by omega), hsA2_mLt _ (by omega)]; exact hmNExt
      let mC1 := Function.update (Function.update mB (SBase + 6) (BitVec.ofNat w batchBufBase))
        (SBase + 7) (BitVec.ofNat w edgeBufBase)
      have hsC1_props : sC1.pc = pc3 + 155 ∧ sC1.halted = false ∧
          sC1.regs 0 = BitVec.ofNat w batchBufBase ∧ sC1.regs 1 = BitVec.ofNat w nExt ∧
          sC1.regs 7 = BitVec.ofNat w SBase ∧ sC1.mem = mC1 := by
        refine ⟨by simp [sC1, phase3c1Prog, execPlain, stepPlain],
          by simp [sC1, phase3c1Prog, execPlain, stepPlain, hh], ?_, ?_,
          by simp [sC1, phase3c1Prog, execPlain, stepPlain, hrB7], ?_⟩
        · simp [sC1, phase3c1Prog, execPlain, stepPlain, hrB7, bv_ofNat_add,
            bv_toNat_ofNat_lt (show SBase + 5 < 2 ^ w by omega), hmB_5,
            bv_toNat_ofNat_lt (show SBase + 18 < 2 ^ w by omega), hmB18, batchBufBase]
        · simp [sC1, phase3c1Prog, execPlain, stepPlain, hrB7, bv_ofNat_add,
            bv_toNat_ofNat_lt (show SBase + 5 < 2 ^ w by omega), hmB_5,
            bv_toNat_ofNat_lt (show SBase + 18 < 2 ^ w by omega), hmB18,
            bv_toNat_ofNat_lt (show SBase + 6 < 2 ^ w by omega),
            bv_toNat_ofNat_lt (show SBase < 2 ^ w by omega),
            Function.update_of_ne (show SBase ≠ SBase + 6 by omega), hmB_0,
            bv_toNat_ofNat_lt (show memBound + 17 < 2 ^ w by omega),
            Function.update_of_ne (show memBound + 17 ≠ SBase + 6 by omega), hmB_nExt]
        · simp only [sC1, phase3c1Prog, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, hrB7,
            bv_ofNat_add, Function.update_self,
            Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6),
            Function.update_of_ne (by decide : (7 : Fin 8) ≠ 0),
            Function.update_of_ne (by decide : (7 : Fin 8) ≠ 1),
            Function.update_of_ne (by decide : (7 : Fin 8) ≠ 2),
            Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
            Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
            Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 8) ≠ 6),
            Function.update_of_ne (by decide : (6 : Fin 8) ≠ 1),
            Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2),
            Function.update_of_ne (by decide : (2 : Fin 8) ≠ 6),
            bv_toNat_ofNat_lt (show SBase + 5 < 2 ^ w by omega), hmB_5,
            bv_toNat_ofNat_lt (show SBase + 18 < 2 ^ w by omega), hmB18,
            bv_toNat_ofNat_lt (show SBase + 6 < 2 ^ w by omega),
            bv_toNat_ofNat_lt (show SBase < 2 ^ w by omega),
            Function.update_of_ne (show SBase ≠ SBase + 6 by omega), hmB_0,
            bv_toNat_ofNat_lt (show memBound + 17 < 2 ^ w by omega),
            Function.update_of_ne (show memBound + 17 ≠ SBase + 6 by omega), hmB_nExt,
            bv_toNat_ofNat_lt (show SBase + 7 < 2 ^ w by omega), mC1, edgeBufBase, batchBufBase]
      obtain ⟨hC1pc, hC1h, hC1r0, hC1r1, hC1r7, hC1m⟩ := hsC1_props
      -- `zeroLoopProg` (`pc3 + 155 .. pc3 + 162`, `5 * nExt + 4` steps)
      obtain ⟨rZ, hrZpres, dZL⟩ := hZLSpec hAtZL (by omega) sC1 hC1pc hC1h hC1r0 hC1r1
      have hrZ7 : rZ 7 = BitVec.ofNat w SBase := (hrZpres 7 (by decide)).trans hC1r7
      let mZ : ℕ → BitVec w := fun a => if batchBufBase ≤ a ∧ a < batchBufBase + nExt then 0 else mC1 a
      -- `phase3c2Prog` (`pc3 + 163 .. pc3 + 185`, 23 steps)
      have dC2 := detExec_plainSeq phase3c2Prog hAtC2
        (by intro i hi; simp [phase3c2Prog] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        { st with pc := pc3 + 163, regs := rZ, mem := mZ } rfl hh
      let sC2 := execPlain phase3c2Prog { st with pc := pc3 + 163, regs := rZ, mem := mZ }
      have hmZ_6 : mZ (SBase + 6) = BitVec.ofNat w batchBufBase := by
        dsimp only [mZ, mC1]; rw [if_neg (by omega), Function.update_of_ne (by omega), Function.update_self]
      have hsC2_mem : sC2.mem =
          Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update mZ (SBase + 8) (BitVec.ofNat w 1))
                    (SBase + 9) (BitVec.ofNat w 0))
                  (SBase + 10) (BitVec.ofNat w 0))
                (SBase + 13) (BitVec.ofNat w 0))
              (SBase + 11) (BitVec.ofNat w batchBufBase))
            (SBase + 12) (BitVec.ofNat w batchBufBase) := by
        simp only [sC2, phase3c2Prog, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, hrZ7,
          bv_ofNat_add, Function.update_self,
          Function.update_of_ne (by decide : (7 : Fin 8) ≠ 0),
          Function.update_of_ne (by decide : (7 : Fin 8) ≠ 6),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
          bv_toNat_ofNat_lt (show SBase + 8 < 2 ^ w by omega),
          bv_toNat_ofNat_lt (show SBase + 9 < 2 ^ w by omega),
          bv_toNat_ofNat_lt (show SBase + 10 < 2 ^ w by omega),
          bv_toNat_ofNat_lt (show SBase + 13 < 2 ^ w by omega),
          bv_toNat_ofNat_lt (show SBase + 6 < 2 ^ w by omega),
          Function.update_of_ne (show SBase + 6 ≠ SBase + 13 by omega),
          Function.update_of_ne (show SBase + 6 ≠ SBase + 10 by omega),
          Function.update_of_ne (show SBase + 6 ≠ SBase + 9 by omega),
          Function.update_of_ne (show SBase + 6 ≠ SBase + 8 by omega), hmZ_6,
          bv_toNat_ofNat_lt (show SBase + 11 < 2 ^ w by omega),
          bv_toNat_ofNat_lt (show SBase + 12 < 2 ^ w by omega)]
      have hmS_unch : ∀ a, a ≠ SBase + 8 → a ≠ SBase + 9 → a ≠ SBase + 10 →
          a ≠ SBase + 11 → a ≠ SBase + 12 → a ≠ SBase + 13 → sC2.mem a = mZ a :=
        fun a h8 h9 h10 h11 h12 h13 => by
          rw [hsC2_mem, Function.update_of_ne h12, Function.update_of_ne h11,
              Function.update_of_ne h13, Function.update_of_ne h10,
              Function.update_of_ne h9, Function.update_of_ne h8]
      have hmZ_unch : ∀ a, a ≠ SBase + 6 → a ≠ SBase + 7 → ¬ (batchBufBase ≤ a ∧ a < batchBufBase + nExt) →
          mZ a = mB a := fun a h6 h7 hbb => by
        dsimp only [mZ, mC1]; rw [if_neg hbb, Function.update_of_ne h7, Function.update_of_ne h6]
      obtain ⟨hhC, hevC⟩ := hCont ζ sC2.regs sC2.mem
        (by simp [sC2, phase3c2Prog, execPlain, stepPlain, hrZ7])
        (by rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega)]; exact hmB_0)
        (by rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega),
              hmBPres _ (by omega) (by omega) (by omega) (by omega), hsA2_mem,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hA1_m1)
        (by rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega),
              hmBPres _ (by omega) (by omega) (by omega) (by omega), hsA2_mem,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hA1_m2)
        (by rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega),
              hmBPres _ (by omega) (by omega) (by omega) (by omega), hsA2_mem,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hA1_m3)
        (by rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega),
              hmBPres _ (by omega) (by omega) (by omega) (by omega), hsA2_mem,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_self])
        (by rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega)]; exact hmB_5)
        (by rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmZ_6)
        (by rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            dsimp only [mZ, mC1]; rw [if_neg (by omega), Function.update_self])
        (by rw [hsC2_mem]; simp)
        (by rw [hsC2_mem]; simp)
        (by rw [hsC2_mem]; simp)
        (by rw [hsC2_mem]; simp [batchBufBase, ζBufBase])
        (by rw [hsC2_mem]; simp [batchBufBase, ζBufBase])
        (by rw [hsC2_mem]; simp)
        (fun b => by
          rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega)]; exact hmBZOff b)
        (fun b s => by
          have hltOff : outerWordOff w outerW b.1 + s.1 < outerWordOff w outerW numOuter := by
            have h1 : outerWordOff w outerW (b.1 + 1) ≤ outerWordOff w outerW numOuter := by
              unfold outerWordOff; refine Finset.sum_le_sum fun i _ => ?_
              split_ifs <;> omega
            rw [outerWordOff_succ w outerW b.1 b.2] at h1
            have hs : s.1 < outerNumWords w outerW ⟨b.1, b.2⟩ := s.2
            omega
          rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega)]; exact hmBZBuf b s)
        (fun x => by
          rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          dsimp only [mZ]; rw [if_pos (by omega)])
        (fun a ha => by
          rw [hmS_unch _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hmZ_unch _ (by omega) (by omega) (by omega),
              hmBPres _ (by omega) (by omega) (by omega) (by omega)]
          exact hsA2_mLt a ha)
      have dCAll : DetExec prog (18 + (5 * nExt + 4) + 23) { st with pc := pc3 + 137, regs := rB, mem := mB }
          { st with pc := pc3 + 186, regs := sC2.regs, mem := sC2.mem } := by
        have hC1' : DetExec prog 18 { st with pc := pc3 + 137, regs := rB, mem := mB } sC1 := by
          rw [show phase3c1Prog.length = 18 from rfl] at dC1; exact dC1
        have hZL' : DetExec prog (5 * nExt + 4) sC1 { st with pc := pc3 + 163, regs := rZ, mem := mZ } := by
          have hseq : { sC1 with pc := pc3 + 155 + 8, regs := rZ, mem := fun a => if batchBufBase ≤ a ∧ a < batchBufBase + nExt then 0 else sC1.mem a } =
              { st with pc := pc3 + 163, regs := rZ, mem := mZ } := by
            rw [hC1m]; cases st; simp [sC1, phase3c1Prog, execPlain, stepPlain, mZ]
          rwa [hseq] at dZL
        have hC2' : DetExec prog 23 { st with pc := pc3 + 163, regs := rZ, mem := mZ }
            { st with pc := pc3 + 186, regs := sC2.regs, mem := sC2.mem } := by
          have hseq : sC2 = { st with pc := pc3 + 186, regs := sC2.regs, mem := sC2.mem } := by
            cases st; simp [sC2, phase3c2Prog, execPlain, stepPlain]
          rw [show phase3c2Prog.length = 23 from rfl] at dC2
          exact hseq ▸ dC2
        exact (hC1'.trans hZL').trans hC2'
      refine ⟨dCAll.haltsWithin (by omega) (haltsWithin_mono prog (by omega) hhC), ?_⟩
      rw [dCAll.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p prog hhC (by omega), hevC])
    (fuel - (4 * w + 47)) (by omega)
  refine ⟨dPre3.haltsWithin (by omega) hP3b.1, ?_⟩
  rw [dPre3.evalCount_eq p (by omega), hP3b.2]

end SimpleOmega94.SpeedupRAMMid

open SimpleOmega94 in
theorem solution :
    let progAt : RAMProgram → ℕ → RAMProgram → Prop := fun prog pc₀ sub =>
      ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]
    let evalCount : ∀ (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ}, RAMProgram → ℕ → RAMState w → ZMod p :=
      fun p _ {w} prog n =>
        Nat.rec (motive := fun _ => RAMState w → ZMod p)
          (fun st => if st.halted && st.accepted then 1 else 0)
          (fun _ ih st =>
            if st.halted then (if st.accepted then 1 else 0)
            else
              match prog[st.pc]? with
              | some (.guessBit _) =>
                ih (ramStep prog st false).1 + ih (ramStep prog st true).1
              | _ =>
                ih (ramStep prog st false).1) n
    let haltsWithin : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → Prop :=
      fun {w} prog n =>
        Nat.rec (motive := fun _ => RAMState w → Prop)
          (fun st => st.halted = true)
          (fun _ ih st => st.halted = true ∨ ∀ c : Bool, ih (ramStep prog st c).1) n
    let detExec : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → RAMState w → Prop :=
      fun {w} prog k =>
        Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (ramStep prog s₁ false).1 s₂) k
    let outerNumWords : (w : ℕ) → {nO : ℕ} → (Fin nO → ℕ) → Fin nO → ℕ :=
      fun w {_} outerW b => (outerW b + w - 1) / w
    let outerWordOff : (w : ℕ) → {nO : ℕ} → (Fin nO → ℕ) → ℕ → ℕ :=
      fun w {_} outerW k => ∑ i : Fin _, if i.1 < k then outerNumWords w outerW i else 0
    let sliceWord : ∀ {w aw : ℕ}, (Fin aw → Bool) → ℕ → BitVec w :=
      fun {w aw} v s =>
        let subLen := min w (aw - s * w)
        BitVec.ofNat w (∑ off : Fin subLen,
          if hoff : s * w + off.1 < aw then if v ⟨s * w + off.1, hoff⟩ then 2 ^ off.1 else 0 else 0)
    ∃ (phase3Prog : (ℕ → RAMProgram) → (ℕ → RAMProgram) → ℕ → RAMProgram),
      (∀ (findAnchorProg zeroLoopProg : ℕ → RAMProgram),
        (∀ pc, (findAnchorProg pc).length = 8) →
        (∀ pc, (zeroLoopProg pc).length = 8) →
        ∀ pc3, (phase3Prog findAnchorProg zeroLoopProg pc3).length = 186) ∧
      (∀ (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (_hw : 4 ≤ w)
        {findAnchorProg zeroLoopProg : ℕ → RAMProgram},
        (∀ pc, (findAnchorProg pc).length = 8) →
        (∀ {prog : RAMProgram} {pc₀ : ℕ}, progAt prog pc₀ (findAnchorProg pc₀) →
          ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
            ∃ regs' : Fin 8 → BitVec w,
              (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
              regs' 0 = BitVec.ofNat w (2 ^ (w - 1)) ∧
              detExec prog (4 * w + 2) st { st with pc := pc₀ + 8, regs := regs' }) →
        (∀ pc, (zeroLoopProg pc).length = 8) →
        (∀ {prog : RAMProgram} {pc₀ dst n : ℕ}, progAt prog pc₀ (zeroLoopProg pc₀) →
          dst + n < 2 ^ w →
          ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
            st.regs 0 = BitVec.ofNat w dst → st.regs 1 = BitVec.ofNat w n →
            ∃ regs' : Fin 8 → BitVec w,
              (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
              detExec prog (5 * n + 4) st
                { st with
                  pc := pc₀ + 8
                  regs := regs'
                  mem := fun a => if dst ≤ a ∧ a < dst + n then 0 else st.mem a }) →
        ∀ {prog : RAMProgram} {pc3 memBound SBase outPtr numCells numOuter outerWPtr cellRecPtr nExt : ℕ}
          (outerW : Fin numOuter → ℕ),
          progAt prog pc3 (phase3Prog findAnchorProg zeroLoopProg pc3) →
          outPtr + 6 ≤ memBound → outerWPtr + numOuter ≤ memBound →
          memBound + 19 ≤ SBase →
          SBase + 32 + numOuter + (∑ b : Fin numOuter, outerW b) + nExt < 2 ^ (w - 1) →
          ∀ (st : RAMState w), st.pc = pc3 → st.halted = false →
            st.mem (2 ^ (w - 1)) = BitVec.ofNat w memBound →
            st.mem (memBound + 16) = BitVec.ofNat w SBase →
            st.mem (memBound + 7) = BitVec.ofNat w w →
            st.mem (memBound + 17) = BitVec.ofNat w nExt →
            st.mem 0 = BitVec.ofNat w outPtr →
            st.mem (outPtr + 0) = BitVec.ofNat w numCells →
            st.mem (outPtr + 1) = BitVec.ofNat w numOuter →
            st.mem (outPtr + 4) = BitVec.ofNat w outerWPtr →
            st.mem (outPtr + 5) = BitVec.ofNat w cellRecPtr →
            (∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b)) →
            ∀ (remFuel : ℕ) (val : ((b : Fin numOuter) → Fin (outerW b) → Bool) → ZMod p),
              (∀ (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
                (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
                let ζBufBase := SBase + 32 + numOuter
                let batchBufBase := ζBufBase + outerWordOff w outerW numOuter
                let edgeBufBase := batchBufBase + nExt
                regs 7 = BitVec.ofNat w SBase →
                mem' (SBase + 0) = BitVec.ofNat w memBound →
                mem' (SBase + 1) = BitVec.ofNat w numCells →
                mem' (SBase + 2) = BitVec.ofNat w numOuter →
                mem' (SBase + 3) = BitVec.ofNat w outerWPtr →
                mem' (SBase + 4) = BitVec.ofNat w cellRecPtr →
                mem' (SBase + 5) = BitVec.ofNat w ζBufBase →
                mem' (SBase + 6) = BitVec.ofNat w batchBufBase →
                mem' (SBase + 7) = BitVec.ofNat w edgeBufBase →
                mem' (SBase + 8) = BitVec.ofNat w 1 →
                mem' (SBase + 9) = BitVec.ofNat w 0 →
                mem' (SBase + 10) = BitVec.ofNat w 0 →
                mem' (SBase + 11) = BitVec.ofNat w batchBufBase →
                mem' (SBase + 12) = BitVec.ofNat w batchBufBase →
                mem' (SBase + 13) = BitVec.ofNat w 0 →
                (∀ b : Fin numOuter,
                  mem' (SBase + 32 + b.1) = BitVec.ofNat w (outerWordOff w outerW b.1)) →
                (∀ (b : Fin numOuter) (s : Fin (outerNumWords w outerW b)),
                  mem' (ζBufBase + outerWordOff w outerW b.1 + s.1) = sliceWord (ζ b) s.1) →
                (∀ x : Fin nExt, mem' (batchBufBase + x.1) = 0) →
                (∀ a, a < SBase → mem' a = st.mem a) →
                let stC : RAMState w := { st with pc := pc3 + 186, regs := regs, mem := mem' }
                haltsWithin prog remFuel stC ∧ evalCount p prog remFuel stC = val ζ) →
              ∀ (fuel : ℕ),
                4 * w + 40 * numOuter + 50 * (∑ b : Fin numOuter, outerW b) + 5 * nExt + 110 + remFuel ≤ fuel →
                haltsWithin prog fuel st ∧
                evalCount p prog fuel st = ∑ ζ : (b : Fin numOuter) → Fin (outerW b) → Bool, val ζ) := by
  exact ⟨SimpleOmega94.SpeedupRAMMid.phase3Prog,
    SimpleOmega94.SpeedupRAMMid.phase3Prog_length,
    fun p _ w hw _ _ hFALen hFASpec hZLLen hZLSpec =>
      SimpleOmega94.SpeedupRAMMid.phase3_spec p hw hFALen hFASpec hZLLen hZLSpec⟩
