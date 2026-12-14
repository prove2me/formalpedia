-- Prove2me | solution 1 for SimpleOmega94.speedup_ram_shell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:14:45.027591+00:00
-- url     : https://prove2.me/submissions/f824caa4-7247-416f-91c1-d6bd3bd586d1

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.SpeedupRAM

/-! ## Section 1: Exact Big-Step / Count Semantics & Composable RAM Execution -/

/-- Run `prog` for `T` steps starting from an arbitrary state `st0`. -/
private def ramRunFrom {w : ℕ} (prog : RAMProgram) (st0 : RAMState w) :
    (T : ℕ) → (Fin T → Bool) → RAMState w × Bool
  | 0, _ => (st0, true)
  | T + 1, coins =>
    let (st, ok) := ramRunFrom prog st0 T (fun i => coins i.castSucc)
    let c := coins (Fin.last T)
    let (st', used) := ramStep prog st c
    (st', ok && (used || !c))

private lemma ramRun_eq_ramRunFrom {w : ℕ} (prog : RAMProgram) (D : ℕ → BitVec w) :
    ∀ (T : ℕ) (coins : Fin T → Bool),
      ramRun prog D T coins = ramRunFrom prog (RAMState.init w D) T coins
  | 0, _ => rfl
  | T + 1, coins => by
    simp only [ramRun, ramRunFrom, ramRun_eq_ramRunFrom prog D T]

private lemma ramRunFrom_succ_first {w : ℕ} (prog : RAMProgram) (st0 : RAMState w) :
    ∀ (T : ℕ) (coins : Fin (T + 1) → Bool),
      ramRunFrom prog st0 (T + 1) coins =
        let (st1, used0) := ramStep prog st0 (coins 0)
        let (stF, okF) := ramRunFrom prog st1 T (fun i => coins i.succ)
        (stF, (used0 || !coins 0) && okF)
  | 0, coins => by
    simp only [ramRunFrom, Bool.true_and, Bool.and_true]
    rfl
  | T + 1, coins => by
    conv_lhs => unfold ramRunFrom
    have ih := ramRunFrom_succ_first prog st0 T (fun i => coins i.castSucc)
    rw [ih]
    conv_rhs => dsimp only; unfold ramRunFrom
    have h0 : coins (0 : Fin (T + 1)).castSucc = coins 0 := rfl
    have hlast : coins (Fin.last T).succ = coins (Fin.last (T + 1)) := rfl
    have htail : (fun i : Fin T => coins i.castSucc.succ) = fun i : Fin T => coins i.succ.castSucc := rfl
    simp only [h0, hlast, htail, Bool.and_assoc]

private lemma ramRunFrom_halted {w : ℕ} (prog : RAMProgram) (st : RAMState w) (hh : st.halted = true) :
    ∀ (T : ℕ) (coins : Fin T → Bool),
      ramRunFrom prog st T coins = (st, decide (∀ i : Fin T, coins i = false))
  | 0, _ => by simp [ramRunFrom]
  | T + 1, coins => by
    rw [ramRunFrom_succ_first]
    have hstep : ramStep prog st (coins 0) = (st, false) := by simp [ramStep, hh]
    rw [hstep]; dsimp only
    rw [ramRunFrom_halted prog st hh T]
    simp only [Bool.false_or, Prod.mk.injEq, true_and]
    cases hc0 : coins 0
    · simp only [Bool.not_false, Bool.true_and]
      refine decide_eq_decide.mpr ⟨fun hall i => ?_, fun hall i => hall i.succ⟩
      cases i using Fin.cases with
      | zero => exact hc0
      | succ j => exact hall j
    · simp only [Bool.not_true, Bool.false_and]
      symm; refine decide_eq_false (fun hall => by have := hall 0; rw [hc0] at this; exact Bool.noConfusion this)

/-- Recursive exact accepting-path counter over `ZMod p` (equivalent to `ramAcceptCount`). -/
private def evalCount (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram) :
    ℕ → RAMState w → ZMod p
  | 0, st => if st.halted && st.accepted then 1 else 0
  | n + 1, st =>
    if st.halted then (if st.accepted then 1 else 0)
    else
      match prog[st.pc]? with
      | some (.guessBit _) =>
        evalCount p prog n (ramStep prog st false).1 +
        evalCount p prog n (ramStep prog st true).1
      | _ =>
        evalCount p prog n (ramStep prog st false).1

/-- Total halting within `n` steps on every coin branch. -/
private def haltsWithin {w : ℕ} (prog : RAMProgram) : ℕ → RAMState w → Prop
  | 0, st => st.halted = true
  | n + 1, st => st.halted = true ∨ ∀ c : Bool, haltsWithin prog n (ramStep prog st c).1

private lemma haltsWithin_halted {w : ℕ} (prog : RAMProgram) (st : RAMState w)
    (hh : st.halted = true) (n : ℕ) : haltsWithin prog n st := by
  cases n with
  | zero => exact hh
  | succ _ => exact Or.inl hh

private lemma haltsWithin_mono {w : ℕ} (prog : RAMProgram) :
    ∀ {n₁ n₂ : ℕ} {st : RAMState w}, n₁ ≤ n₂ → haltsWithin prog n₁ st → haltsWithin prog n₂ st
  | 0, n₂, st, _, h => haltsWithin_halted prog st h n₂
  | n₁ + 1, n₂, st, hle, h => by
    cases n₂ with
    | zero => omega
    | succ m =>
      rcases h with hh | hstep
      · exact Or.inl hh
      · exact Or.inr fun c => haltsWithin_mono prog (by omega) (hstep c)

private lemma evalCount_halted (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram)
    (st : RAMState w) (hh : st.halted = true) :
    ∀ n : ℕ, evalCount p prog n st = if st.accepted then 1 else 0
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
      rcases h with hh | hstep
      · rw [evalCount_halted p prog st hh (m + 1), evalCount_halted p prog st hh (n₁ + 1)]
      · by_cases hh : st.halted = true
        · rw [evalCount_halted p prog st hh (m + 1), evalCount_halted p prog st hh (n₁ + 1)]
        · have hhF : st.halted = false := Bool.eq_false_iff.mpr hh
          simp only [evalCount, hhF, Bool.false_eq_true, ite_false]
          cases hpc : prog[st.pc]? with
          | none => exact evalCount_eq_of_haltsWithin p prog (hstep false) (by omega)
          | some instr =>
            cases instr with
            | guessBit d =>
              rw [evalCount_eq_of_haltsWithin p prog (hstep false) (by omega),
                  evalCount_eq_of_haltsWithin p prog (hstep true) (by omega)]
            | _ => exact evalCount_eq_of_haltsWithin p prog (hstep false) (by omega)

private lemma haltsWithin_implies_halted {w : ℕ} (prog : RAMProgram) :
    ∀ {T : ℕ} {st : RAMState w},
      haltsWithin prog T st → ∀ coins : Fin T → Bool, (ramRunFrom prog st T coins).1.halted = true
  | 0, st, h, _ => h
  | T + 1, st, h, coins => by
    rw [ramRunFrom_succ_first]
    rcases h with hh | hstep
    · rw [show ramStep prog st (coins 0) = (st, false) by simp [ramStep, hh]]; dsimp only
      rw [ramRunFrom_halted prog st hh T]
      exact hh
    · exact haltsWithin_implies_halted prog (hstep (coins 0)) (fun i => coins i.succ)

private lemma ramStep_nonGuess {w : ℕ} (prog : RAMProgram) (st : RAMState w)
    (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d)) (c : Bool) :
    ramStep prog st c = ((ramStep prog st false).1, false) := by
  unfold ramStep
  by_cases hh : st.halted = true
  · simp [hh]
  · simp only [hh]
    cases hpc : prog[st.pc]? with
    | none => simp
    | some instr =>
      cases instr with
      | guessBit d => exact absurd hpc (hng d)
      | _ => simp

private lemma ramStep_guess {w : ℕ} (prog : RAMProgram) (st : RAMState w)
    (hh : st.halted = false) (d : Fin 8) (hpc : prog[st.pc]? = some (.guessBit d)) (c : Bool) :
    (ramStep prog st c).2 = true := by
  simp [ramStep, hh, hpc]

private def finSuccEquiv (T : ℕ) : (Fin (T + 1) → Bool) ≃ Bool × (Fin T → Bool) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  right_inv p := by
    rcases p with ⟨b, g⟩; rfl

private lemma ramRunFrom_acceptSum_eq_evalCount (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ}
    (prog : RAMProgram) :
    ∀ (T : ℕ) (st : RAMState w),
      (∑ coins : Fin T → Bool,
        if (ramRunFrom prog st T coins).2 && (ramRunFrom prog st T coins).1.halted &&
           (ramRunFrom prog st T coins).1.accepted then (1 : ZMod p) else 0) =
      evalCount p prog T st := by
  intro T
  induction T with
  | zero =>
    intro st
    simp only [ramRunFrom, evalCount, Bool.true_and, Finset.univ_unique, Finset.sum_singleton]
  | succ T ih =>
    intro st
    rw [Fintype.sum_equiv (finSuccEquiv T) _
      (fun pr : Bool × (Fin T → Bool) =>
        let coins := (finSuccEquiv T).symm pr
        if (ramRunFrom prog st (T + 1) coins).2 && (ramRunFrom prog st (T + 1) coins).1.halted &&
           (ramRunFrom prog st (T + 1) coins).1.accepted then (1 : ZMod p) else 0)
      (fun f => by simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have heval : ∀ (b : Bool) (g : Fin T → Bool),
        ramRunFrom prog st (T + 1) ((finSuccEquiv T).symm (b, g)) =
          let (st1, used0) := ramStep prog st b
          let (stF, okF) := ramRunFrom prog st1 T g
          (stF, (used0 || !b) && okF) := fun b g => by
      rw [ramRunFrom_succ_first]; rfl
    simp only [heval]
    by_cases hh : st.halted = true
    · rw [evalCount_halted p prog st hh (T + 1)]
      have hst : ∀ b : Bool, ramStep prog st b = (st, false) := fun b => by simp [ramStep, hh]
      simp only [hst, Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
        Finset.sum_const_zero, zero_add, Bool.not_false, Bool.true_and]
      rw [ih st, evalCount_halted p prog st hh T]
    · have hhF : st.halted = false := Bool.eq_false_iff.mpr hh
      simp only [evalCount, hhF, Bool.false_eq_true, ite_false]
      have hnonGuessCase : (∀ d, prog[st.pc]? ≠ some (.guessBit d)) →
          (∑ g : Fin T → Bool,
            let x := ramStep prog st true
            let y := ramRunFrom prog x.1 T g
            if ((x.2 || !true) && y.2) && y.1.halted && y.1.accepted then (1 : ZMod p) else 0) +
          (∑ g : Fin T → Bool,
            let x := ramStep prog st false
            let y := ramRunFrom prog x.1 T g
            if ((x.2 || !false) && y.2) && y.1.halted && y.1.accepted then (1 : ZMod p) else 0) =
          evalCount p prog T (ramStep prog st false).1 := fun hng => by
        have hsT : ramStep prog st true = ((ramStep prog st false).1, false) := ramStep_nonGuess prog st hng true
        have hsF : (ramStep prog st false).2 = false := congrArg Prod.snd (ramStep_nonGuess prog st hng false)
        simp only [hsT, hsF, Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
          Finset.sum_const_zero, zero_add, Bool.not_false, Bool.true_and]
        exact ih (ramStep prog st false).1
      cases hpc : prog[st.pc]? with
      | none => exact hnonGuessCase fun d h => by rw [hpc] at h; cases h
      | some instr =>
        cases instr with
        | guessBit d =>
          have hsT : (ramStep prog st true).2 = true := ramStep_guess prog st hhF d hpc true
          have hsF : (ramStep prog st false).2 = true := ramStep_guess prog st hhF d hpc false
          simp only [hsT, hsF, Bool.true_or, Bool.true_and]
          rw [ih (ramStep prog st true).1, ih (ramStep prog st false).1, add_comm]
        | _ => exact hnonGuessCase fun d h => by rw [hpc] at h; cases h

private lemma ramAcceptCount_eq_evalCount (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ}
    (prog : RAMProgram) (T : ℕ) (D : ℕ → BitVec w) :
    ramAcceptCount p prog T D = evalCount p prog T (RAMState.init w D) := by
  unfold ramAcceptCount ramAccepts
  simp only [ramRun_eq_ramRunFrom]
  exact ramRunFrom_acceptSum_eq_evalCount p prog T (RAMState.init w D)

/-! ### Deterministic execution (`DetExec`) & subprogram embedding (`progAt`) -/

/-- Execute `k` deterministic (non-guess) steps from `st` reaching `st'`. -/
private inductive DetExec {w : ℕ} (prog : RAMProgram) : ℕ → RAMState w → RAMState w → Prop
  | refl (st : RAMState w) : DetExec prog 0 st st
  | step {k : ℕ} {st st1 st2 : RAMState w}
      (hh : st.halted = false)
      (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d))
      (h1 : (ramStep prog st false).1 = st1)
      (hrest : DetExec prog k st1 st2) :
      DetExec prog (k + 1) st st2

private lemma DetExec.trans {w : ℕ} {prog : RAMProgram} {k₁ k₂ : ℕ} {st₀ st₁ st₂ : RAMState w}
    (h₁ : DetExec prog k₁ st₀ st₁) (h₂ : DetExec prog k₂ st₁ st₂) :
    DetExec prog (k₁ + k₂) st₀ st₂ := by
  induction h₁ with
  | refl => simpa using h₂
  | @step k' _ _ _ hh hng h1 _ ih =>
    rw [show k' + 1 + k₂ = k' + k₂ + 1 by omega]
    exact DetExec.step hh hng h1 (ih h₂)

private lemma DetExec.single {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    (hh : st.halted = false) (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d)) :
    DetExec prog 1 st (ramStep prog st false).1 :=
  DetExec.step hh hng rfl (DetExec.refl _)

private lemma DetExec.haltsWithin {w : ℕ} {prog : RAMProgram} {k : ℕ} {st₀ st₁ : RAMState w}
    (h : DetExec prog k st₀ st₁) {fuel : ℕ} (hf : k ≤ fuel)
    (h1 : haltsWithin prog (fuel - k) st₁) : haltsWithin prog fuel st₀ := by
  induction h generalizing fuel with
  | refl => simpa using h1
  | step hh hng hstep _ ih =>
    cases fuel with
    | zero => omega
    | succ m =>
      refine Or.inr fun c => ?_
      rw [ramStep_nonGuess prog _ hng c, hstep]
      exact ih (by omega) (by simpa [Nat.succ_sub_succ] using h1)

private lemma DetExec.evalCount_eq (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} {prog : RAMProgram}
    {k : ℕ} {st₀ st₁ : RAMState w}
    (h : DetExec prog k st₀ st₁) {fuel : ℕ} (hf : k ≤ fuel) :
    evalCount p prog fuel st₀ = evalCount p prog (fuel - k) st₁ := by
  induction h generalizing fuel with
  | refl => simp
  | @step k' st _ _ hh hng hstep _ ih =>
    cases fuel with
    | zero => omega
    | succ m =>
      simp only [evalCount, hh, Bool.false_eq_true, ite_false, Nat.succ_sub_succ]
      cases hpc : prog[st.pc]? with
      | none =>
        rw [hstep]; exact ih (by omega)
      | some instr =>
        cases instr with
        | guessBit d => exact absurd hpc (hng d)
        | _ => rw [hstep]; exact ih (by omega)

/-- Subprogram placement predicate: `sub` sits verbatim at `prog[base .. base + sub.length - 1]`. -/
private def progAt (prog : RAMProgram) (base : ℕ) (sub : RAMProgram) : Prop :=
  ∀ i (hi : i < sub.length), prog[base + i]? = some sub[i]

private lemma progAt_self (sub : RAMProgram) : progAt sub 0 sub := by
  intro i hi; simp [hi]

private lemma progAt_append_left {p₁ p₂ sub : RAMProgram} {base : ℕ}
    (h : progAt p₁ base sub) : progAt (p₁ ++ p₂) base sub := by
  intro i hi
  have h1 := h i hi
  have hlt : base + i < p₁.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h1
    cases h1
  rw [List.getElem?_append_left hlt]; exact h1

private lemma progAt_append_right {p₁ p₂ sub : RAMProgram} {base : ℕ}
    (h : progAt p₂ base sub) : progAt (p₁ ++ p₂) (p₁.length + base) sub := by
  intro i hi
  rw [add_assoc, List.getElem?_append_right (by omega)]
  simpa using h i hi

private lemma progAt_getElem? {prog sub : RAMProgram} {base i : ℕ}
    (h : progAt prog base sub) (hi : i < sub.length) (instr : RAMInstr)
    (heq : sub[i] = instr) : prog[base + i]? = some instr := by
  rw [h i hi, heq]

/-! ## Section 2: Unconditional Diagonalization (`diagProg`) -/

/-- Relocate a program by `off`, redirecting out-of-range targets to `off + len`. -/
private def shiftInstr (len off : ℕ) : RAMInstr → RAMInstr
  | .branchLt a b tgt => .branchLt a b (if tgt < len then off + tgt else off + len)
  | instr => instr

private def relocateProg (off : ℕ) (prog : RAMProgram) : RAMProgram :=
  prog.map (shiftInstr prog.length off)

private def mkDiagProg (Sim : RAMProgram) : RAMProgram :=
  [ .guessBit 0,
    .loadImm 1 1,
    .branchLt 0 1 4,
    .branchLt 2 1 5,
    .haltAccept,
    .loadImm 0 0,
    .loadImm 1 0 ] ++ relocateProg 7 Sim

private lemma evalCount_relocate (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ}
    (Sim : RAMProgram) (pre : RAMProgram) (hlen : pre.length = 7) :
    ∀ (n : ℕ) (st : RAMState w),
      evalCount p (pre ++ relocateProg 7 Sim) n
        { st with pc := if st.pc < Sim.length then 7 + st.pc else 7 + Sim.length } =
      evalCount p Sim n st := by
  intro n
  induction n with
  | zero => intro st; simp [evalCount]
  | succ n ih =>
    intro st
    by_cases hh : st.halted = true
    · simp [evalCount, hh]
    · have hhF : st.halted = false := Bool.eq_false_iff.mpr hh
      simp only [evalCount, hhF, Bool.false_eq_true, ite_false]
      by_cases hpc : st.pc < Sim.length
      · have hget : (pre ++ relocateProg 7 Sim)[7 + st.pc]? =
            some (shiftInstr Sim.length 7 Sim[st.pc]) := by
          rw [← hlen, List.getElem?_append_right (by omega)]
          simp [relocateProg, hpc]
        have hgetS : Sim[st.pc]? = some Sim[st.pc] := List.getElem?_eq_getElem hpc
        simp only [if_pos hpc, hget, hgetS]
        have hpc1 : (if st.pc + 1 < Sim.length then 7 + (st.pc + 1) else 7 + Sim.length) = 7 + st.pc + 1 := by
          split_ifs <;> omega
        have hplain_rel : ∀ (instr : RAMInstr), Sim[st.pc] = instr →
            (∀ d, instr ≠ .guessBit d) → (∀ a b tgt, instr ≠ .branchLt a b tgt) →
            instr ≠ .haltAccept → instr ≠ .haltReject →
            evalCount p (pre ++ relocateProg 7 Sim) n
              (ramStep (pre ++ relocateProg 7 Sim) { st with pc := 7 + st.pc, halted := false } false).1 =
            evalCount p Sim n (ramStep Sim st false).1 := by
          intro instr heqi hngi hbri hacc_i hrej_i
          have hsh : shiftInstr Sim.length 7 instr = instr := by
            cases instr with
            | branchLt a b tgt => exact absurd rfl (hbri a b tgt)
            | _ => rfl
          have hstep :
              (ramStep (pre ++ relocateProg 7 Sim) { st with pc := 7 + st.pc, halted := false } false).1 =
                { (ramStep Sim st false).1 with pc := 7 + st.pc + 1 } ∧
              (ramStep Sim st false).1.pc = st.pc + 1 := by
            have hst_eq : { st with pc := 7 + st.pc, halted := false } = { st with pc := 7 + st.pc } := by
              cases st; simp only [RAMState.mk.injEq, true_and, and_true]; exact hhF.symm
            rw [hst_eq]
            cases instr with
            | guessBit d => exact absurd rfl (hngi d)
            | branchLt a b tgt => exact absurd rfl (hbri a b tgt)
            | haltAccept => exact absurd rfl hacc_i
            | haltReject => exact absurd rfl hrej_i
            | _ => simp [ramStep, hhF, hget, hgetS, heqi, shiftInstr]
          rw [hstep.1]
          simpa [hstep.2, hpc1] using ih (ramStep Sim st false).1
        cases hinstr : Sim[st.pc] with
        | guessBit d =>
          simp only [shiftInstr, ramStep, hhF, Bool.false_eq_true, ite_false, ite_true, hget, hgetS, hinstr]
          have ihF := ih { st with pc := st.pc + 1, regs := Function.update st.regs d 0 }
          have ihT := ih { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w 1) }
          simp only [hpc1, hhF] at ihF ihT
          rw [ihF, ihT]
        | branchLt a b tgt =>
          simp only [shiftInstr, ramStep, hhF, Bool.false_eq_true, ite_false, hget, hgetS, hinstr]
          by_cases hlt : (st.regs a).toNat < (st.regs b).toNat
          · simp only [if_pos hlt]
            simpa [hhF] using ih { st with pc := tgt }
          · simp only [if_neg hlt]
            simpa [hpc1, hhF] using ih { st with pc := st.pc + 1 }
        | haltAccept =>
          simp only [shiftInstr, ramStep, hhF, Bool.false_eq_true, ite_false, hget, hgetS, hinstr]
          rw [evalCount_halted, evalCount_halted] <;> rfl
        | haltReject =>
          simp only [shiftInstr, ramStep, hhF, Bool.false_eq_true, ite_false, hget, hgetS, hinstr]
          rw [evalCount_halted, evalCount_halted] <;> rfl
        | _ =>
          dsimp only [shiftInstr]
          exact hplain_rel _ hinstr (by intro _ h; cases h) (by intro _ _ _ h; cases h) (by intro h; cases h) (by intro h; cases h)
      · have hnone1 : (pre ++ relocateProg 7 Sim)[7 + Sim.length]? = none :=
          List.getElem?_eq_none (by simp [relocateProg, hlen])
        have hnone2 : Sim[st.pc]? = none := List.getElem?_eq_none (by omega)
        simp only [if_neg hpc, hnone1, hnone2, ramStep, hhF, Bool.false_eq_true, ite_false]
        rw [evalCount_halted, evalCount_halted] <;> rfl

private lemma diagProg_acceptCount (p : ℕ) [Fact (Nat.Prime p)] (Sim : RAMProgram)
    (w T : ℕ) (D : ℕ → BitVec w) (hw : 1 ≤ w) (hT : 6 ≤ T) :
    ramAcceptCount p (mkDiagProg Sim) T D = 1 + ramAcceptCount p Sim (T - 6) D := by
  rw [ramAcceptCount_eq_evalCount, ramAcceptCount_eq_evalCount]
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have h0nat : (0 : BitVec w).toNat = 0 := by simp
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 6 := ⟨T - 6, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- Unfold step 0: guessBit 0
  have hget : ∀ i < 7, (mkDiagProg Sim)[i]? =
      ([RAMInstr.guessBit 0, .loadImm 1 1, .branchLt 0 1 4, .branchLt 2 1 5,
        .haltAccept, .loadImm 0 0, .loadImm 1 0] : RAMProgram)[i]? := fun i hi => by
    unfold mkDiagProg; rw [List.getElem?_append_left (by simp; omega)]
  -- Step 0 (T = m + 6)
  have hstep0 : evalCount p (mkDiagProg Sim) (m + 6) (RAMState.init w D) =
      evalCount p (mkDiagProg Sim) (m + 5)
        { pc := 1, regs := Function.update (fun _ => 0) 0 0, mem := D, halted := false, accepted := false } +
      evalCount p (mkDiagProg Sim) (m + 5)
        { pc := 1, regs := Function.update (fun _ => 0) 0 (BitVec.ofNat w 1), mem := D, halted := false, accepted := false } := by
    conv_lhs => unfold evalCount
    simp only [RAMState.init, hget 0 (by omega), List.getElem?_cons_zero,
      Bool.false_eq_true, ite_false, ite_true, ramStep, zero_add]
  rw [hstep0]
  -- Branch 0 (coin = false): 3 deterministic steps to haltAccept
  have hB0 : evalCount p (mkDiagProg Sim) (m + 5)
      { pc := 1, regs := Function.update (fun _ => 0) 0 0, mem := D, halted := false, accepted := false } = 1 := by
    let s0 : RAMState w := { pc := 1, regs := Function.update (fun _ => 0) 0 0, mem := D, halted := false, accepted := false }
    let s1 : RAMState w := { s0 with pc := 2, regs := Function.update s0.regs 1 (BitVec.ofNat w 1) }
    let s2 : RAMState w := { s1 with pc := 4 }
    let s3 : RAMState w := { s2 with halted := true, accepted := true }
    have d1 : DetExec (mkDiagProg Sim) 1 s0 s1 := by
      have := DetExec.single (prog := mkDiagProg Sim) (st := s0) rfl (fun d h => by rw [show s0.pc = 1 from rfl, hget 1 (by omega)] at h; cases h)
      simpa [s0, s1, ramStep, hget 1 (by omega)] using this
    have d2 : DetExec (mkDiagProg Sim) 1 s1 s2 := by
      have h1 := DetExec.single (prog := mkDiagProg Sim) (st := s1) rfl (fun d h => by rw [show s1.pc = 2 from rfl, hget 2 (by omega)] at h; cases h)
      have hr0 : (s1.regs 0).toNat = 0 := by simp [s1, s0]
      have hr1 : (s1.regs 1).toNat = 1 := by simp [s1, h1nat]
      have hst : (ramStep (mkDiagProg Sim) s1 false).1 = s2 := by
        unfold ramStep
        rw [show s1.halted = false from rfl, show s1.pc = 2 from rfl, hget 2 (by omega)]
        dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
        rw [hr0, hr1]; simp [s2, s1, s0]
      rwa [hst] at h1
    have d3 : DetExec (mkDiagProg Sim) 1 s2 s3 := by
      have := DetExec.single (prog := mkDiagProg Sim) (st := s2) rfl (fun d h => by rw [show s2.pc = 4 from rfl, hget 4 (by omega)] at h; cases h)
      simpa [s2, s3, ramStep, hget 4 (by omega)] using this
    rw [((d1.trans d2).trans d3).evalCount_eq p (by omega), evalCount_halted _ _ _ rfl]; simp
  -- Branch 1 (coin = true): 5 deterministic steps to pc = 7 with zeroed regs
  have hB1 : evalCount p (mkDiagProg Sim) (m + 5)
      { pc := 1, regs := Function.update (fun _ => 0) 0 (BitVec.ofNat w 1), mem := D,
        halted := false, accepted := false } = evalCount p Sim m (RAMState.init w D) := by
    let s0 : RAMState w := { pc := 1, regs := Function.update (fun _ => 0) 0 (BitVec.ofNat w 1), mem := D, halted := false, accepted := false }
    let s1 : RAMState w := { s0 with pc := 2, regs := Function.update s0.regs 1 (BitVec.ofNat w 1) }
    let s2 : RAMState w := { s1 with pc := 3 }
    let s3 : RAMState w := { s2 with pc := 5 }
    let s4 : RAMState w := { s3 with pc := 6, regs := Function.update s3.regs 0 (BitVec.ofNat w 0) }
    let s5 : RAMState w := { pc := 7, regs := fun _ => 0, mem := D, halted := false, accepted := false }
    have d1 : DetExec (mkDiagProg Sim) 1 s0 s1 := by
      have := DetExec.single (prog := mkDiagProg Sim) (st := s0) rfl (fun d h => by rw [show s0.pc = 1 from rfl, hget 1 (by omega)] at h; cases h)
      simpa [s0, s1, ramStep, hget 1 (by omega)] using this
    have d2 : DetExec (mkDiagProg Sim) 1 s1 s2 := by
      have h1 := DetExec.single (prog := mkDiagProg Sim) (st := s1) rfl (fun d h => by rw [show s1.pc = 2 from rfl, hget 2 (by omega)] at h; cases h)
      have hr0 : (s1.regs 0).toNat = 1 := by simp [s1, s0, h1nat]
      have hr1 : (s1.regs 1).toNat = 1 := by simp [s1, h1nat]
      have hst : (ramStep (mkDiagProg Sim) s1 false).1 = s2 := by
        unfold ramStep
        rw [show s1.halted = false from rfl, show s1.pc = 2 from rfl, hget 2 (by omega)]
        dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
        rw [hr0, hr1]; simp [s2, s1, s0]
      rwa [hst] at h1
    have d3 : DetExec (mkDiagProg Sim) 1 s2 s3 := by
      have h1 := DetExec.single (prog := mkDiagProg Sim) (st := s2) rfl (fun d h => by rw [show s2.pc = 3 from rfl, hget 3 (by omega)] at h; cases h)
      have hr2 : (s2.regs 2).toNat = 0 := by simp [s2, s1, s0]
      have hr1 : (s2.regs 1).toNat = 1 := by simp [s2, s1, h1nat]
      have hst : (ramStep (mkDiagProg Sim) s2 false).1 = s3 := by
        unfold ramStep
        rw [show s2.halted = false from rfl, show s2.pc = 3 from rfl, hget 3 (by omega)]
        dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
        rw [hr2, hr1]; simp [s3, s2, s1, s0]
      rwa [hst] at h1
    have d4 : DetExec (mkDiagProg Sim) 1 s3 s4 := by
      have := DetExec.single (prog := mkDiagProg Sim) (st := s3) rfl (fun d h => by rw [show s3.pc = 5 from rfl, hget 5 (by omega)] at h; cases h)
      simpa [s3, s4, ramStep, hget 5 (by omega)] using this
    have d5 : DetExec (mkDiagProg Sim) 1 s4 s5 := by
      have := DetExec.single (prog := mkDiagProg Sim) (st := s4) rfl (fun d h => by rw [show s4.pc = 6 from rfl, hget 6 (by omega)] at h; cases h)
      have hregs : Function.update s4.regs 1 (BitVec.ofNat w 0) = fun _ : Fin 8 => (0 : BitVec w) := by
        funext r; fin_cases r <;> simp [s4, s3, s2, s1, s0, Function.update]
      simpa [s4, s5, ramStep, hget 6 (by omega), hregs] using this
    have hdet : DetExec (mkDiagProg Sim) 5 s0 s5 := (((d1.trans d2).trans d3).trans d4).trans d5
    rw [hdet.evalCount_eq p (by omega)]
    simp only [Nat.add_sub_cancel]
    have hrel := evalCount_relocate p Sim
      [.guessBit 0, .loadImm 1 1, .branchLt 0 1 4, .branchLt 2 1 5, .haltAccept, .loadImm 0 0, .loadImm 1 0]
      rfl m (RAMState.init w D)
    by_cases hSim0 : 0 < Sim.length
    · simpa [s5, RAMState.init, hSim0, mkDiagProg] using hrel
    · have hSlen : Sim.length = 0 := by omega
      simpa [s5, RAMState.init, hSlen, mkDiagProg] using hrel
  rw [hB0, hB1]

/-! ## Section 3: Relocating `progH3` via 3-Instruction Expansion (`relocH3`) -/

private def relocH3Instr (L offH3 phase3Pc : ℕ) : RAMInstr → List RAMInstr
  | .haltAccept => [.loadImm 0 0, .loadImm 1 1, .branchLt 0 1 phase3Pc]
  | .haltReject => [.haltReject, .haltReject, .haltReject]
  | .branchLt a b tgt =>
      [.branchLt a b (if tgt < L then offH3 + 3 * tgt else offH3 + 3 * L),
       .branchLt 0 0 0, .branchLt 0 0 0]
  | op => [op, .branchLt 0 0 0, .branchLt 0 0 0]

private lemma relocH3Instr_length (L offH3 phase3Pc : ℕ) (instr : RAMInstr) :
    (relocH3Instr L offH3 phase3Pc instr).length = 3 := by
  cases instr <;> rfl

private def relocH3 (progH3 : RAMProgram) (offH3 phase3Pc : ℕ) : RAMProgram :=
  (progH3.map (relocH3Instr progH3.length offH3 phase3Pc)).flatten ++ [.haltReject]

private lemma relocH3_flatten_length (L offH3 phase3Pc : ℕ) (l : List RAMInstr) :
    (l.map (relocH3Instr L offH3 phase3Pc)).flatten.length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      relocH3Instr_length, ih]
    omega

private lemma relocH3_length (progH3 : RAMProgram) (offH3 phase3Pc : ℕ) :
    (relocH3 progH3 offH3 phase3Pc).length = 3 * progH3.length + 1 := by
  unfold relocH3
  rw [List.length_append, List.length_singleton, relocH3_flatten_length]

private lemma relocH3_get_slot (progH3 : RAMProgram) (offH3 phase3Pc : ℕ)
    (i : ℕ) (hi : i < progH3.length) (k : ℕ) (hk : k < 3) :
    (relocH3 progH3 offH3 phase3Pc)[3 * i + k]'(by rw [relocH3_length]; omega) =
      (relocH3Instr progH3.length offH3 phase3Pc progH3[i])[k]'(by rw [relocH3Instr_length]; exact hk) := by
  have hflat : ∀ (l : List RAMInstr) (j : ℕ) (hj : j < l.length) (k : ℕ) (hk : k < 3),
      ((l.map (relocH3Instr progH3.length offH3 phase3Pc)).flatten)[3 * j + k]'(by
        rw [relocH3_flatten_length]; omega) =
      (relocH3Instr progH3.length offH3 phase3Pc l[j])[k]'(by rw [relocH3Instr_length]; exact hk) := by
    intro l
    induction l with
    | nil => intro _ hj; simp at hj
    | cons a t ih =>
      intro j hj k hk
      cases j with
      | zero =>
        simp only [List.map_cons, List.flatten_cons, mul_zero, zero_add]
        rw [List.getElem_append_left (by rw [relocH3Instr_length]; exact hk)]
        rfl
      | succ j' =>
        simp only [List.map_cons, List.flatten_cons]
        have hlen3 : (relocH3Instr progH3.length offH3 phase3Pc a).length = 3 := relocH3Instr_length _ _ _ _
        rw [List.getElem_append_right (by rw [hlen3]; omega)]
        have hsub : 3 * (j' + 1) + k - (relocH3Instr progH3.length offH3 phase3Pc a).length = 3 * j' + k := by
          rw [hlen3]; omega
        simp only [hsub, List.getElem_cons_succ]
        exact ih j' (by simp at hj; omega) k hk
  unfold relocH3
  rw [List.getElem_append_left (by rw [relocH3_flatten_length]; omega)]
  exact hflat progH3 i hi k hk

private lemma relocH3_get_rej (progH3 : RAMProgram) (offH3 phase3Pc : ℕ) :
    (relocH3 progH3 offH3 phase3Pc)[3 * progH3.length]'(by rw [relocH3_length]; omega) = .haltReject := by
  unfold relocH3
  have hflen := relocH3_flatten_length progH3.length offH3 phase3Pc progH3
  rw [List.getElem_append_right (by rw [hflen])]
  simp [hflen]

/-- Exact simulation & acceptance-count composition theorem for `relocH3`:
every accepting path of `progH3` (in `T` steps) lands cleanly at `phase3Pc` with identical memory,
and every rejecting path halts rejecting; total steps added by `relocH3` are at most `3 * T`. -/
private lemma relocH3_sim (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (hw : 1 ≤ w)
    (Sim progH3 : RAMProgram) (offH3 phase3Pc : ℕ)
    (hAt : progAt Sim offH3 (relocH3 progH3 offH3 phase3Pc))
    (remFuel : ℕ) (val : (ℕ → BitVec w) → ZMod p) :
    ∀ (t : ℕ) (st : RAMState w),
      st.halted = false →
      (∀ coins : Fin t → Bool, (ramRunFrom progH3 st t coins).1.halted = true) →
      (∀ (coins : Fin t → Bool),
        let r := ramRunFrom progH3 st t coins
        r.2 = true → r.1.halted = true → r.1.accepted = true →
        ∀ (regs : Fin 8 → BitVec w) (acc : Bool),
          let contSt : RAMState w := { pc := phase3Pc, regs := regs, mem := r.1.mem, halted := false, accepted := acc }
          haltsWithin Sim remFuel contSt ∧ evalCount p Sim remFuel contSt = val r.1.mem) →
      ∀ (fuel : ℕ), 3 * t + remFuel ≤ fuel →
        let stR : RAMState w :=
          { st with pc := if st.pc < progH3.length then offH3 + 3 * st.pc else offH3 + 3 * progH3.length }
        haltsWithin Sim fuel stR ∧
        evalCount p Sim fuel stR =
          ∑ coins : Fin t → Bool,
            let r := ramRunFrom progH3 st t coins
            if r.2 && r.1.halted && r.1.accepted then val r.1.mem else 0 := by
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  intro t
  induction t with
  | zero =>
    intro st hhF hhalt
    have := hhalt Fin.elim0
    simp [ramRunFrom, hhF] at this
  | succ t ih =>
    intro st hhF hhalt hacc fuel hfuel
    dsimp only
    have hsplit_sum :
        (∑ coins : Fin (t + 1) → Bool,
          let r := ramRunFrom progH3 st (t + 1) coins
          if r.2 && r.1.halted && r.1.accepted then val r.1.mem else 0) =
        (∑ g : Fin t → Bool,
          let (st1, used0) := ramStep progH3 st true
          let r := ramRunFrom progH3 st1 t g
          if ((used0 || !true) && r.2) && r.1.halted && r.1.accepted then val r.1.mem else 0) +
        (∑ g : Fin t → Bool,
          let (st1, used0) := ramStep progH3 st false
          let r := ramRunFrom progH3 st1 t g
          if ((used0 || !false) && r.2) && r.1.halted && r.1.accepted then val r.1.mem else 0) := by
      rw [Fintype.sum_equiv (finSuccEquiv t) _
        (fun pr : Bool × (Fin t → Bool) =>
          let r := ramRunFrom progH3 st (t + 1) ((finSuccEquiv t).symm pr)
          if r.2 && r.1.halted && r.1.accepted then val r.1.mem else 0)
        (fun f => by simp only [Equiv.symm_apply_apply])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro g _ <;>
        (rw [ramRunFrom_succ_first]; rfl)
    by_cases hpc : st.pc < progH3.length
    · simp only [if_pos hpc]
      have hgetH : progH3[st.pc]? = some progH3[st.pc] := List.getElem?_eq_getElem hpc
      have hgetS : ∀ (k : ℕ) (hk : k < 3),
          Sim[offH3 + (3 * st.pc + k)]? =
            some ((relocH3Instr progH3.length offH3 phase3Pc progH3[st.pc])[k]'(by rw [relocH3Instr_length]; exact hk)) :=
        fun k hk => progAt_getElem? hAt (by rw [relocH3_length]; omega) _ (relocH3_get_slot progH3 offH3 phase3Pc st.pc hpc k hk)
      have hS0 : Sim[offH3 + 3 * st.pc]? =
          some ((relocH3Instr progH3.length offH3 phase3Pc progH3[st.pc])[0]'(by rw [relocH3Instr_length]; omega)) := by
        simpa using hgetS 0 (by omega)
      have hS1 : Sim[offH3 + 3 * st.pc + 1]? =
          some ((relocH3Instr progH3.length offH3 phase3Pc progH3[st.pc])[1]'(by rw [relocH3Instr_length]; omega)) := by
        simpa [add_assoc] using hgetS 1 (by omega)
      have hS2 : Sim[offH3 + 3 * st.pc + 2]? =
          some ((relocH3Instr progH3.length offH3 phase3Pc progH3[st.pc])[2]'(by rw [relocH3Instr_length]; omega)) := by
        simpa [add_assoc] using hgetS 2 (by omega)
      -- Helper for stepping 2 no-ops (`branchLt 0 0 0`) and reaching `offH3 + 3 * (st.pc + 1)`
      have hnoops : ∀ (stM : RAMState w),
          stM.halted = false → stM.pc = offH3 + 3 * st.pc + 1 →
          Sim[offH3 + 3 * st.pc + 1]? = some (.branchLt 0 0 0) →
          Sim[offH3 + 3 * st.pc + 2]? = some (.branchLt 0 0 0) →
          DetExec Sim 2 stM { stM with pc := offH3 + 3 * (st.pc + 1) } := by
        intro stM hMh hMpc h1 h2
        have hstep1 : DetExec Sim 1 stM { stM with pc := offH3 + 3 * st.pc + 2 } := by
          have := DetExec.single (prog := Sim) (st := stM) hMh (fun d h => by rw [hMpc, h1] at h; cases h)
          simpa [ramStep, hMh, hMpc, h1] using this
        have hstep2 : DetExec Sim 1 { stM with pc := offH3 + 3 * st.pc + 2 } { stM with pc := offH3 + 3 * (st.pc + 1) } := by
          have := DetExec.single (prog := Sim) (st := { stM with pc := offH3 + 3 * st.pc + 2 }) hMh
            (fun d h => by rw [h2] at h; cases h)
          simpa [ramStep, hMh, h2, show offH3 + 3 * st.pc + 2 + 1 = offH3 + 3 * (st.pc + 1) by omega] using this
        exact hstep1.trans hstep2
      have hplain : ∀ (instr : RAMInstr),
          progH3[st.pc] = instr →
          (∀ d, instr ≠ .guessBit d) →
          (∀ a b tgt, instr ≠ .branchLt a b tgt) →
          instr ≠ .haltAccept → instr ≠ .haltReject →
          haltsWithin Sim fuel { st with pc := offH3 + 3 * st.pc } ∧
          evalCount p Sim fuel { st with pc := offH3 + 3 * st.pc } =
            ∑ coins : Fin (t + 1) → Bool,
              let r := ramRunFrom progH3 st (t + 1) coins
              if r.2 && r.1.halted && r.1.accepted then val r.1.mem else 0 := by
        intro instr heqi hngi hbri hacc_i hrej_i
        have hrel_i : relocH3Instr progH3.length offH3 phase3Pc instr = [instr, .branchLt 0 0 0, .branchLt 0 0 0] := by
          cases instr with
          | haltAccept => exact absurd rfl hacc_i
          | haltReject => exact absurd rfl hrej_i
          | branchLt a b tgt => exact absurd rfl (hbri a b tgt)
          | _ => rfl
        simp only [heqi, hrel_i, List.getElem_cons_zero, List.getElem_cons_succ] at hS0 hS1 hS2
        rw [heqi] at hgetH
        let stA : RAMState w := { st with pc := offH3 + 3 * st.pc }
        have hngH : ∀ d, progH3[st.pc]? ≠ some (.guessBit d) := fun d h => by
          rw [hgetH] at h; cases h; exact hngi d rfl
        have hstepH : ∀ c, ramStep progH3 st c = ((ramStep progH3 st false).1, false) := ramStep_nonGuess progH3 st hngH
        have hst1_props :
            (ramStep progH3 st false).1.pc = st.pc + 1 ∧
            (ramStep progH3 st false).1.halted = false ∧
            (ramStep Sim stA false).1 = { (ramStep progH3 st false).1 with pc := offH3 + 3 * st.pc + 1 } := by
          cases instr with
          | haltAccept => exact absurd rfl hacc_i
          | haltReject => exact absurd rfl hrej_i
          | branchLt a b tgt => exact absurd rfl (hbri a b tgt)
          | guessBit d => exact absurd rfl (hngi d)
          | _ => simp [stA, ramStep, hhF, hS0, hgetH]
        obtain ⟨hst1_pc, hst1_h, hst1S⟩ := hst1_props
        have hdet1 : DetExec Sim 1 stA { (ramStep progH3 st false).1 with pc := offH3 + 3 * st.pc + 1 } := by
          have := DetExec.single (prog := Sim) (st := stA) hhF (fun d h => by rw [show stA.pc = offH3 + 3 * st.pc from rfl, hS0] at h; cases h; exact hngi d rfl)
          rwa [hst1S] at this
        have hpc1 : (if (ramStep progH3 st false).1.pc < progH3.length then offH3 + 3 * (ramStep progH3 st false).1.pc else offH3 + 3 * progH3.length) =
            offH3 + 3 * (st.pc + 1) := by rw [hst1_pc]; split_ifs <;> omega
        have hdet3 : DetExec Sim 3 stA
            { (ramStep progH3 st false).1 with pc := if (ramStep progH3 st false).1.pc < progH3.length then offH3 + 3 * (ramStep progH3 st false).1.pc else offH3 + 3 * progH3.length } := by
          simpa [hpc1] using hdet1.trans (hnoops { (ramStep progH3 st false).1 with pc := offH3 + 3 * st.pc + 1 } hst1_h rfl hS1 hS2)
        have hhal1 : ∀ g : Fin t → Bool, (ramRunFrom progH3 (ramStep progH3 st false).1 t g).1.halted = true := fun g => by
          have := hhalt ((finSuccEquiv t).symm (false, g))
          rw [ramRunFrom_succ_first] at this; exact this
        have hacc1 : ∀ g : Fin t → Bool,
            let r := ramRunFrom progH3 (ramStep progH3 st false).1 t g
            r.2 = true → r.1.halted = true → r.1.accepted = true →
            ∀ regs acc,
              let contSt : RAMState w := { pc := phase3Pc, regs := regs, mem := r.1.mem, halted := false, accepted := acc }
              haltsWithin Sim remFuel contSt ∧ evalCount p Sim remFuel contSt = val r.1.mem := fun g hr2 hrh hra regs acc => by
          have h0 := hacc ((finSuccEquiv t).symm (false, g))
          rw [ramRunFrom_succ_first] at h0
          simp only [finSuccEquiv, Equiv.coe_fn_symm_mk, Fin.cases_zero, Fin.cases_succ, Bool.not_false, Bool.or_true, Bool.true_and] at h0
          exact h0 hr2 hrh hra regs acc
        obtain ⟨hh_ih, hev_ih⟩ := ih (ramStep progH3 st false).1 hst1_h hhal1 hacc1 (fuel - 3) (by omega)
        refine ⟨hdet3.haltsWithin (by omega) hh_ih, ?_⟩
        rw [hdet3.evalCount_eq p (by omega), hev_ih, hsplit_sum]
        have hstepT : ramStep progH3 st true = ((ramStep progH3 st false).1, false) := hstepH true
        have hstepF2 : (ramStep progH3 st false).2 = false := congrArg Prod.snd (hstepH false)
        simp only [hstepT, hstepF2, Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
          Finset.sum_const_zero, zero_add, Bool.not_false, Bool.true_and]
      cases hinstr : progH3[st.pc] with
      | haltAccept =>
        simp only [hinstr, relocH3Instr, List.getElem_cons_zero, List.getElem_cons_succ] at hS0 hS1 hS2
        rw [hinstr] at hgetH
        let stA : RAMState w := { st with pc := offH3 + 3 * st.pc }
        let st1 : RAMState w := { stA with pc := offH3 + 3 * st.pc + 1, regs := Function.update st.regs 0 (BitVec.ofNat w 0) }
        let st2 : RAMState w := { st1 with pc := offH3 + 3 * st.pc + 2, regs := Function.update st1.regs 1 (BitVec.ofNat w 1) }
        let st3 : RAMState w := { pc := phase3Pc, regs := st2.regs, mem := st.mem, halted := false, accepted := st.accepted }
        have hdet : DetExec Sim 3 stA st3 := by
          have d1 : DetExec Sim 1 stA st1 := by
            have := DetExec.single (prog := Sim) (st := stA) hhF (fun d h => by rw [show stA.pc = offH3 + 3 * st.pc from rfl, hS0] at h; cases h)
            simpa [stA, st1, ramStep, hhF, hS0] using this
          have d2 : DetExec Sim 1 st1 st2 := by
            have := DetExec.single (prog := Sim) (st := st1) hhF (fun d h => by rw [show st1.pc = offH3 + 3 * st.pc + 1 from rfl, hS1] at h; cases h)
            simpa [st1, st2, stA, ramStep, hhF, hS1] using this
          have d3 : DetExec Sim 1 st2 st3 := by
            have h1 := DetExec.single (prog := Sim) (st := st2) hhF (fun d h => by rw [show st2.pc = offH3 + 3 * st.pc + 2 from rfl, hS2] at h; cases h)
            have hr0 : (st2.regs 0).toNat = 0 := by simp [st2, st1, h0nat]
            have hr1 : (st2.regs 1).toNat = 1 := by simp [st2, h1nat]
            have hst3 : (ramStep Sim st2 false).1 = st3 := by
              unfold ramStep
              rw [show st2.halted = false from hhF, show st2.pc = offH3 + 3 * st.pc + 2 from rfl, hS2]
              dsimp only; rw [hr0, hr1]; simp only [Nat.zero_lt_one, ite_true]
              cases st; simp [stA, st1, st2, st3] at hhF ⊢
            rwa [hst3] at h1
          exact (d1.trans d2).trans d3
        have hacc0 := hacc (fun _ => false)
        have hrun0 : ramRunFrom progH3 st (t + 1) (fun _ => false) = ({ st with halted := true, accepted := true }, true) := by
          rw [ramRunFrom_succ_first]
          simp [ramStep, hhF, hgetH, ramRunFrom_halted progH3 { st with halted := true, accepted := true } rfl]
        rw [hrun0] at hacc0
        obtain ⟨hhCont, hevCont⟩ := hacc0 rfl rfl rfl st2.regs st.accepted
        have hhal : haltsWithin Sim fuel stA :=
          hdet.haltsWithin (by omega) (haltsWithin_mono Sim (by omega) hhCont)
        refine ⟨hhal, ?_⟩
        rw [hdet.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p Sim hhCont (by omega), hevCont]
        rw [hsplit_sum]
        have hstepH : ∀ b, ramStep progH3 st b = ({ st with halted := true, accepted := true }, false) := fun b => by
          simp [ramStep, hhF, hgetH]
        simp only [hstepH, Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
          Finset.sum_const_zero, zero_add, Bool.not_false, Bool.true_and,
          ramRunFrom_halted progH3 { st with halted := true, accepted := true } rfl, Bool.and_true]
        rw [Finset.sum_eq_single (fun _ : Fin t => false)]
        · simp
        · intro g _ hne
          have hnot : ¬ (∀ i : Fin t, g i = false) := fun hall => hne (funext hall)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      | haltReject =>
        simp only [hinstr, relocH3Instr, List.getElem_cons_zero] at hS0
        rw [hinstr] at hgetH
        let stA : RAMState w := { st with pc := offH3 + 3 * st.pc }
        have hdet : DetExec Sim 1 stA { stA with halted := true, accepted := false } := by
          have := DetExec.single (prog := Sim) (st := stA) hhF (fun d h => by rw [show stA.pc = offH3 + 3 * st.pc from rfl, hS0] at h; cases h)
          simpa [stA, ramStep, hhF, hS0] using this
        refine ⟨hdet.haltsWithin (by omega) (haltsWithin_halted Sim _ rfl _), ?_⟩
        rw [hdet.evalCount_eq p (by omega), evalCount_halted p Sim _ rfl]
        simp only [Bool.false_eq_true, ite_false, hsplit_sum]
        have hstepH : ∀ b, ramStep progH3 st b = ({ st with halted := true, accepted := false }, false) := fun b => by
          simp [ramStep, hhF, hgetH]
        simp [hstepH, ramRunFrom_halted progH3 { st with halted := true, accepted := false } rfl]
      | guessBit d =>
        simp only [hinstr, relocH3Instr, List.getElem_cons_zero, List.getElem_cons_succ] at hS0 hS1 hS2
        rw [hinstr] at hgetH
        let stA : RAMState w := { st with pc := offH3 + 3 * st.pc }
        have hbranch : ∀ c : Bool,
            let st1 := (ramStep progH3 st c).1
            haltsWithin Sim (fuel - 1) (ramStep Sim stA c).1 ∧
            evalCount p Sim (fuel - 1) (ramStep Sim stA c).1 =
              ∑ g : Fin t → Bool,
                let r := ramRunFrom progH3 st1 t g
                if r.2 && r.1.halted && r.1.accepted then val r.1.mem else 0 := by
          intro c
          dsimp only
          have hst1 : (ramStep progH3 st c).1 =
              { st with pc := st.pc + 1, regs := Function.update st.regs d (if c then BitVec.ofNat w 1 else 0) } := by
            simp [ramStep, hhF, hgetH]
          have hst1S : (ramStep Sim stA c).1 =
              { st with pc := offH3 + 3 * st.pc + 1, regs := Function.update st.regs d (if c then BitVec.ofNat w 1 else 0) } := by
            simp [stA, ramStep, hhF, hS0]
          have hpc1 : (if st.pc + 1 < progH3.length then offH3 + 3 * (st.pc + 1) else offH3 + 3 * progH3.length) =
              offH3 + 3 * (st.pc + 1) := by split_ifs <;> omega
          have hdet2 : DetExec Sim 2 (ramStep Sim stA c).1
              { (ramStep progH3 st c).1 with pc := if (ramStep progH3 st c).1.pc < progH3.length then offH3 + 3 * (ramStep progH3 st c).1.pc else offH3 + 3 * progH3.length } := by
            rw [hst1S, hst1]
            simpa [hpc1] using hnoops { st with pc := offH3 + 3 * st.pc + 1, regs := Function.update st.regs d (if c then BitVec.ofNat w 1 else 0) } hhF rfl hS1 hS2
          have hhal1 : ∀ g : Fin t → Bool, (ramRunFrom progH3 (ramStep progH3 st c).1 t g).1.halted = true := fun g => by
            have := hhalt ((finSuccEquiv t).symm (c, g))
            rw [ramRunFrom_succ_first] at this; exact this
          have hacc1 : ∀ g : Fin t → Bool,
              let r := ramRunFrom progH3 (ramStep progH3 st c).1 t g
              r.2 = true → r.1.halted = true → r.1.accepted = true →
              ∀ regs acc,
                let contSt : RAMState w := { pc := phase3Pc, regs := regs, mem := r.1.mem, halted := false, accepted := acc }
                haltsWithin Sim remFuel contSt ∧ evalCount p Sim remFuel contSt = val r.1.mem := fun g hr2 hrh hra regs acc => by
            have h0 := hacc ((finSuccEquiv t).symm (c, g))
            rw [ramRunFrom_succ_first] at h0
            have hused : (ramStep progH3 st c).2 = true := ramStep_guess progH3 st hhF d hgetH c
            simp only [finSuccEquiv, Equiv.coe_fn_symm_mk, Fin.cases_zero, Fin.cases_succ, hused, Bool.true_or, Bool.true_and] at h0
            exact h0 hr2 hrh hra regs acc
          obtain ⟨hh_ih, hev_ih⟩ := ih (ramStep progH3 st c).1 (by rw [hst1]; exact hhF) hhal1 hacc1 (fuel - 3) (by omega)
          refine ⟨hdet2.haltsWithin (by omega) (by simpa [Nat.sub_sub] using hh_ih), ?_⟩
          rw [hdet2.evalCount_eq p (by omega)]
          simpa [Nat.sub_sub] using hev_ih
        cases fuel with
        | zero => omega
        | succ m =>
          refine ⟨Or.inr fun c => by simpa using (hbranch c).1, ?_⟩
          have hstep0 : evalCount p Sim (m + 1) stA =
              evalCount p Sim m (ramStep Sim stA false).1 + evalCount p Sim m (ramStep Sim stA true).1 := by
            conv_lhs => unfold evalCount
            simp only [show stA.halted = false from hhF, show stA.pc = offH3 + 3 * st.pc from rfl,
              Bool.false_eq_true, ite_false, hS0]
          rw [hstep0, show m = m + 1 - 1 by omega, (hbranch false).2, (hbranch true).2, hsplit_sum, add_comm]
          have husedT : (ramStep progH3 st true).2 = true := ramStep_guess progH3 st hhF d hgetH true
          have husedF : (ramStep progH3 st false).2 = true := ramStep_guess progH3 st hhF d hgetH false
          simp only [husedT, husedF, Bool.true_or, Bool.true_and]
      | branchLt a b tgt =>
        simp only [hinstr, relocH3Instr, List.getElem_cons_zero, List.getElem_cons_succ] at hS0 hS1 hS2
        rw [hinstr] at hgetH
        let stA : RAMState w := { st with pc := offH3 + 3 * st.pc }
        have hngH : ∀ d, progH3[st.pc]? ≠ some (.guessBit d) := fun d h => by rw [hgetH] at h; cases h
        have hstepH : ∀ c, ramStep progH3 st c = ((ramStep progH3 st false).1, false) := ramStep_nonGuess progH3 st hngH
        have hhal1 : ∀ g : Fin t → Bool, (ramRunFrom progH3 (ramStep progH3 st false).1 t g).1.halted = true := fun g => by
          have := hhalt ((finSuccEquiv t).symm (false, g))
          rw [ramRunFrom_succ_first] at this; exact this
        have hacc1 : ∀ g : Fin t → Bool,
            let r := ramRunFrom progH3 (ramStep progH3 st false).1 t g
            r.2 = true → r.1.halted = true → r.1.accepted = true →
            ∀ regs acc,
              let contSt : RAMState w := { pc := phase3Pc, regs := regs, mem := r.1.mem, halted := false, accepted := acc }
              haltsWithin Sim remFuel contSt ∧ evalCount p Sim remFuel contSt = val r.1.mem := fun g hr2 hrh hra regs acc => by
          have h0 := hacc ((finSuccEquiv t).symm (false, g))
          rw [ramRunFrom_succ_first] at h0
          simp only [finSuccEquiv, Equiv.coe_fn_symm_mk, Fin.cases_zero, Fin.cases_succ, Bool.not_false, Bool.or_true, Bool.true_and] at h0
          exact h0 hr2 hrh hra regs acc
        by_cases hlt : (st.regs a).toNat < (st.regs b).toNat
        · have hst1 : (ramStep progH3 st false).1 = { st with pc := tgt } := by
            simp [ramStep, hhF, hgetH, hlt]
          have hdet1 : DetExec Sim 1 stA { st with pc := if tgt < progH3.length then offH3 + 3 * tgt else offH3 + 3 * progH3.length } := by
            have := DetExec.single (prog := Sim) (st := stA) hhF (fun d h => by rw [show stA.pc = offH3 + 3 * st.pc from rfl, hS0] at h; cases h)
            simpa [stA, ramStep, hhF, hS0, hlt] using this
          obtain ⟨hh_ih, hev_ih⟩ := ih { st with pc := tgt } hhF (by rwa [← hst1]) (by rwa [← hst1]) (fuel - 1) (by omega)
          refine ⟨hdet1.haltsWithin (by omega) hh_ih, ?_⟩
          rw [hdet1.evalCount_eq p (by omega), hev_ih, hsplit_sum]
          have hstepT : ramStep progH3 st true = ((ramStep progH3 st false).1, false) := hstepH true
          have hstepF2 : (ramStep progH3 st false).2 = false := congrArg Prod.snd (hstepH false)
          simp only [hstepT, hstepF2, Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
            Finset.sum_const_zero, zero_add, Bool.not_false, Bool.true_and]
          rw [hst1]
        · have hst1 : (ramStep progH3 st false).1 = { st with pc := st.pc + 1 } := by
            simp [ramStep, hhF, hgetH, hlt]
          have hdet1 : DetExec Sim 1 stA { st with pc := offH3 + 3 * st.pc + 1 } := by
            have := DetExec.single (prog := Sim) (st := stA) hhF (fun d h => by rw [show stA.pc = offH3 + 3 * st.pc from rfl, hS0] at h; cases h)
            simpa [stA, ramStep, hhF, hS0, hlt] using this
          have hpc1 : (if st.pc + 1 < progH3.length then offH3 + 3 * (st.pc + 1) else offH3 + 3 * progH3.length) =
              offH3 + 3 * (st.pc + 1) := by split_ifs <;> omega
          have hdet3 : DetExec Sim 3 stA { st with pc := if st.pc + 1 < progH3.length then offH3 + 3 * (st.pc + 1) else offH3 + 3 * progH3.length } := by
            simpa [hpc1] using hdet1.trans (hnoops { st with pc := offH3 + 3 * st.pc + 1 } hhF rfl hS1 hS2)
          obtain ⟨hh_ih, hev_ih⟩ := ih { st with pc := st.pc + 1 } hhF (by rwa [← hst1]) (by rwa [← hst1]) (fuel - 3) (by omega)
          refine ⟨hdet3.haltsWithin (by omega) hh_ih, ?_⟩
          rw [hdet3.evalCount_eq p (by omega), hev_ih, hsplit_sum]
          have hstepT : ramStep progH3 st true = ((ramStep progH3 st false).1, false) := hstepH true
          have hstepF2 : (ramStep progH3 st false).2 = false := congrArg Prod.snd (hstepH false)
          simp only [hstepT, hstepF2, Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
            Finset.sum_const_zero, zero_add, Bool.not_false, Bool.true_and]
          rw [hst1]
      | _ =>
        exact hplain _ hinstr (by intro _ h; cases h) (by intro _ _ _ h; cases h) (by intro h; cases h) (by intro h; cases h)
    · simp only [if_neg hpc]
      have hnoneH : progH3[st.pc]? = none := List.getElem?_eq_none (by omega)
      have hSrej : Sim[offH3 + 3 * progH3.length]? = some .haltReject :=
        progAt_getElem? hAt (by rw [relocH3_length]; omega) _ (relocH3_get_rej progH3 offH3 phase3Pc)
      let stA : RAMState w := { st with pc := offH3 + 3 * progH3.length }
      have hdet : DetExec Sim 1 stA { stA with halted := true, accepted := false } := by
        have := DetExec.single (prog := Sim) (st := stA) hhF (fun d h => by rw [show stA.pc = offH3 + 3 * progH3.length from rfl, hSrej] at h; cases h)
        simpa [stA, ramStep, hhF, hSrej] using this
      refine ⟨hdet.haltsWithin (by omega) (haltsWithin_halted Sim _ rfl _), ?_⟩
      rw [hdet.evalCount_eq p (by omega), evalCount_halted p Sim _ rfl]
      simp only [Bool.false_eq_true, ite_false, hsplit_sum]
      have hstepH : ∀ b, ramStep progH3 st b = ({ st with halted := true, accepted := false }, false) := fun b => by
        simp [ramStep, hhF, hnoneH]
      simp [hstepH, ramRunFrom_halted progH3 { st with halted := true, accepted := false } rfl]

/-! ## Section 4: Verified Assembly Combinators & Reusable RAM Gadgets -/

private lemma progAt_split {prog p₁ p₂ : RAMProgram} {base : ℕ}
    (h : progAt prog base (p₁ ++ p₂)) :
    progAt prog base p₁ ∧ progAt prog (base + p₁.length) p₂ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := h i (by simp; omega)
    rwa [List.getElem_append_left hi] at this
  · have := h (p₁.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simpa [add_assoc] using this

private lemma progAt_singleton {prog : RAMProgram} {base : ℕ} {instr : RAMInstr}
    (h : progAt prog base [instr]) : prog[base]? = some instr := by
  simpa using h 0 (by simp)

private lemma bv_toNat_ofNat_lt {w a : ℕ} (ha : a < 2 ^ w) : (BitVec.ofNat w a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha

private lemma bv_ofNat_add {w a b : ℕ} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private lemma bv_ofNat_sub {w a b : ℕ} (hba : b ≤ a) (ha : a < 2 ^ w) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_toNat_ofNat_lt ha, bv_toNat_ofNat_lt (by omega),
      bv_toNat_ofNat_lt (by omega)]
  have : 2 ^ w - b + a = 2 ^ w + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma bv_extract_lsb0 {w : ℕ} (hw : 1 ≤ w) (x : BitVec w) :
    (x <<< (w - 1)) >>> (w - 1) = if x.getLsbD 0 then BitVec.ofNat w 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  cases i with
  | zero =>
    have hlt : w - 1 < w := by omega
    have h1 : (BitVec.ofNat w 1).getLsbD 0 = true := by
      rw [BitVec.getLsbD_ofNat]; simp [hi]
    cases hx : x.getLsbD 0 <;> simp [hlt, h1, hx]
  | succ k =>
    have hge : ¬ (w - 1 + (k + 1) < w) := by omega
    have h1 : (BitVec.ofNat w 1).getLsbD (k + 1) = false := by
      rw [BitVec.getLsbD_ofNat, Bool.and_eq_false_iff]
      right
      exact Bool.eq_false_iff.mpr fun h => by rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
    cases x.getLsbD 0 <;> simp [hge, h1]

private lemma bv_ushiftRight_getLsbD0 {w : ℕ} (x : BitVec w) (b : ℕ) :
    (x >>> b).getLsbD 0 = x.getLsbD b := by
  simp [BitVec.getLsbD_ushiftRight]

private def isPlainInstr : RAMInstr → Bool
  | .loadImm _ _ | .loadMem _ _ | .storeMem _ _
  | .add _ _ _ | .sub _ _ _ | .xor _ _ _ | .shl _ _ _ | .shr _ _ _ => true
  | _ => false

private def stepPlain {w : ℕ} (instr : RAMInstr) (st : RAMState w) : RAMState w :=
  match instr with
  | .loadImm d val => { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w val) }
  | .loadMem d a => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) }
  | .storeMem a s => { st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a).toNat (st.regs s) }
  | .add d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) }
  | .sub d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) }
  | .xor d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a ^^^ st.regs b) }
  | .shl d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a <<< (st.regs b).toNat) }
  | .shr d a b => { st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a >>> (st.regs b).toNat) }
  | _ => st

private def execPlain {w : ℕ} (seq : List RAMInstr) (st : RAMState w) : RAMState w :=
  seq.foldl (fun s i => stepPlain i s) st

private lemma detExec_plain_one {w : ℕ} {prog : RAMProgram} {st : RAMState w} {instr : RAMInstr}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some instr) (hp : isPlainInstr instr = true) :
    DetExec prog 1 st (stepPlain instr st) := by
  have hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d) := fun d h => by
    rw [hpc] at h; cases h; simp [isPlainInstr] at hp
  have h1 := DetExec.single (prog := prog) (st := st) hh hng
  have hstep : (ramStep prog st false).1 = stepPlain instr st := by
    cases instr <;> simp_all [isPlainInstr, stepPlain, ramStep]
  rwa [hstep] at h1

private lemma stepPlain_pc_halted {w : ℕ} (instr : RAMInstr) (hp : isPlainInstr instr = true)
    (st : RAMState w) :
    (stepPlain instr st).pc = st.pc + 1 ∧ (stepPlain instr st).halted = st.halted := by
  cases instr <;> simp_all [isPlainInstr, stepPlain]

private lemma detExec_plainSeq {w : ℕ} {prog : RAMProgram} {base : ℕ} (seq : List RAMInstr)
    (hAt : progAt prog base seq) (hPlain : ∀ i ∈ seq, isPlainInstr i = true)
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false) :
    DetExec prog seq.length st (execPlain seq st) := by
  induction seq generalizing base st with
  | nil => exact DetExec.refl st
  | cons a t ih =>
    have haP : isPlainInstr a = true := hPlain a (by simp)
    have hpc0 : prog[st.pc]? = some a := by
      rw [hpc]; have h0 := hAt 0 (by simp); rw [add_zero] at h0; exact h0
    have d1 : DetExec prog 1 st (stepPlain a st) := detExec_plain_one hh hpc0 haP
    have ⟨hp1, hh1⟩ := stepPlain_pc_halted a haP st
    have hAtT : progAt prog (base + 1) t := fun i hi => by
      have := hAt (i + 1) (by simp; omega)
      simpa [add_assoc, add_comm, add_left_comm] using this
    have drest := ih hAtT (fun x hx => hPlain x (by simp [hx])) (stepPlain a st) (by omega) (by rw [hh1, hh])
    have hlen : 1 + t.length = (a :: t).length := by simp; omega
    rw [← hlen]
    exact d1.trans drest

private lemma detExec_branchLt_true {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    {a b : Fin 8} {tgt : ℕ}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.branchLt a b tgt))
    (hlt : (st.regs a).toNat < (st.regs b).toNat) :
    DetExec prog 1 st { st with pc := tgt } := by
  have h1 := DetExec.single (prog := prog) (st := st) hh (fun d h => by rw [hpc] at h; cases h)
  have hst : (ramStep prog st false).1 = { st with pc := tgt } := by
    simp [ramStep, hh, hpc, hlt]
  rwa [hst] at h1

private lemma detExec_branchLt_false {w : ℕ} {prog : RAMProgram} {st : RAMState w}
    {a b : Fin 8} {tgt : ℕ}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.branchLt a b tgt))
    (hge : ¬ (st.regs a).toNat < (st.regs b).toNat) :
    DetExec prog 1 st { st with pc := st.pc + 1 } := by
  have h1 := DetExec.single (prog := prog) (st := st) hh (fun d h => by rw [hpc] at h; cases h)
  have hst : (ramStep prog st false).1 = { st with pc := st.pc + 1 } := by
    simp [ramStep, hh, hpc, hge]
  rwa [hst] at h1

private lemma haltsWithin_guessStep {w : ℕ} {prog : RAMProgram} {st : RAMState w} {d : Fin 8} {fuel : ℕ}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.guessBit d)) (hf : 1 ≤ fuel)
    (hF : haltsWithin prog (fuel - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d 0 })
    (hT : haltsWithin prog (fuel - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w 1) }) :
    haltsWithin prog fuel st := by
  cases fuel with
  | zero => omega
  | succ m =>
    refine Or.inr fun c => ?_
    cases c
    · simpa [ramStep, hh, hpc] using hF
    · simpa [ramStep, hh, hpc] using hT

private lemma evalCount_guessStep (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} {prog : RAMProgram}
    {st : RAMState w} {d : Fin 8} {fuel : ℕ}
    (hh : st.halted = false) (hpc : prog[st.pc]? = some (.guessBit d)) (hf : 1 ≤ fuel) :
    evalCount p prog fuel st =
      evalCount p prog (fuel - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d 0 } +
      evalCount p prog (fuel - 1) { st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w 1) } := by
  cases fuel with
  | zero => omega
  | succ m =>
    conv_lhs => unfold evalCount
    simp only [hh, Bool.false_eq_true, ite_false, hpc, ramStep, ite_true, Nat.add_sub_cancel]

/-! ### Micro-gadgets: `loadVar`, `storeVar`, `loadTape`, `jmp` -/

private def loadVar (dst : Fin 8) (idx : ℕ) : RAMProgram :=
  [.loadImm 6 idx, .add 6 7 6, .loadMem dst 6]

private def storeVar (idx : ℕ) (src : Fin 8) : RAMProgram :=
  [.loadImm 6 idx, .add 6 7 6, .storeMem 6 src]

private def loadTape (dst : Fin 8) (idx : ℕ) : RAMProgram :=
  [.loadMem 6 7, .loadImm dst idx, .add 6 6 dst, .loadMem dst 6]

private def jmp (tgt : ℕ) : RAMProgram :=
  [.loadImm 5 0, .loadImm 6 1, .branchLt 5 6 tgt]

private lemma detExec_loadVar {w : ℕ} {prog : RAMProgram} {base idx SBase : ℕ} {dst : Fin 8}
    (hd6 : dst ≠ 6) (hd7 : dst ≠ 7)
    (hAt : progAt prog base (loadVar dst idx))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase) (hsum : SBase + idx < 2 ^ w) :
    DetExec prog 3 st
      { st with
        pc := base + 3
        regs := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + idx)))
          dst (st.mem (SBase + idx)) } := by
  have hd := detExec_plainSeq (loadVar dst idx) hAt (by intro i hi; simp [loadVar] at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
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
  have hd := detExec_plainSeq (storeVar idx src) hAt (by intro i hi; simp [storeVar] at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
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
    (hd6 : dst ≠ 6) (hd7 : dst ≠ 7)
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

private lemma detExec_jmp {w : ℕ} (hw : 1 ≤ w) {prog : RAMProgram} {base tgt : ℕ}
    (hAt : progAt prog base (jmp tgt))
    (st : RAMState w) (hpc : st.pc = base) (hh : st.halted = false) :
    DetExec prog 3 st
      { st with
        pc := tgt
        regs := Function.update (Function.update st.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) } := by
  have hsplit : progAt prog base [.loadImm 5 0, .loadImm 6 1] ∧ progAt prog (base + 2) [.branchLt 5 6 tgt] := by
    simpa [jmp] using progAt_split (p₁ := [.loadImm 5 0, .loadImm 6 1]) (p₂ := [.branchLt 5 6 tgt]) hAt
  have d1 := detExec_plainSeq [.loadImm 5 0, .loadImm 6 1] hsplit.1
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl) st hpc hh
  let st1 : RAMState w :=
    { st with
      pc := base + 2
      regs := Function.update (Function.update st.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1) }
  have hst1 : execPlain [.loadImm 5 0, .loadImm 6 1] st = st1 := by
    simp [execPlain, stepPlain, st1, hpc]
  rw [hst1] at d1
  have hbr : prog[st1.pc]? = some (.branchLt 5 6 tgt) := by
    rw [show st1.pc = base + 2 from rfl]; exact progAt_singleton hsplit.2
  have hlt : (st1.regs 5).toNat < (st1.regs 6).toNat := by
    have h0 : (BitVec.ofNat w 0).toNat = 0 := by simp
    have h1 : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
    simp [st1, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6), h0, h1]
  have d2 := detExec_branchLt_true (st := st1) hh hbr hlt
  exact d1.trans d2

/-! ### Reusable Verified Loop Gadgets: `findAnchor`, `copyBackLoop`, `zeroLoop`, `mulModP`, `emitPkt` -/

/-- Computes `r0 = 2^(w - 1)` in `4 * w + 2` steps, preserving `mem` and `r4..r7`. -/
private def findAnchor (pc₀ : ℕ) : RAMProgram :=
  [ .loadImm 0 1,
    .loadImm 1 1,
    .loadImm 2 0,
    .shl 3 0 1,
    .branchLt 2 3 (pc₀ + 6),
    .branchLt 2 1 (pc₀ + 8),
    .add 0 3 2,
    .branchLt 2 1 (pc₀ + 3) ]

private lemma detExec_findAnchor {w : ℕ} (hw : 2 ≤ w) {prog : RAMProgram} {pc₀ : ℕ}
    (hAt : progAt prog pc₀ (findAnchor pc₀))
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false) :
    ∃ regs', (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
      regs' 0 = BitVec.ofNat w (2 ^ (w - 1)) ∧
      DetExec prog (4 * w + 2) st { st with pc := pc₀ + 8, regs := regs' } := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hg3 : prog[pc₀ + 3]? = some (.shl 3 0 1) := progAt_getElem? hAt (by simp [findAnchor]) _ rfl
  have hg4 : prog[pc₀ + 4]? = some (.branchLt 2 3 (pc₀ + 6)) := progAt_getElem? hAt (by simp [findAnchor]) _ rfl
  have hg5 : prog[pc₀ + 5]? = some (.branchLt 2 1 (pc₀ + 8)) := progAt_getElem? hAt (by simp [findAnchor]) _ rfl
  have hg6 : prog[pc₀ + 6]? = some (.add 0 3 2) := progAt_getElem? hAt (by simp [findAnchor]) _ rfl
  have hg7 : prog[pc₀ + 7]? = some (.branchLt 2 1 (pc₀ + 3)) := progAt_getElem? hAt (by simp [findAnchor]) _ rfl
  have dInit := detExec_plainSeq [.loadImm 0 1, .loadImm 1 1, .loadImm 2 0]
    (progAt_split (p₁ := [.loadImm 0 1, .loadImm 1 1, .loadImm 2 0])
      (p₂ := [.shl 3 0 1, .branchLt 2 3 (pc₀ + 6), .branchLt 2 1 (pc₀ + 8), .add 0 3 2, .branchLt 2 1 (pc₀ + 3)]) hAt).1
    (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
  -- Loop invariant by induction on remaining shifts `rem = w - 1 - k`
  have hloop : ∀ (rem : ℕ) (k : ℕ), k + rem = w - 1 →
      ∀ (regs : Fin 8 → BitVec w),
        regs 0 = BitVec.ofNat w (2 ^ k) → regs 1 = BitVec.ofNat w 1 → regs 2 = BitVec.ofNat w 0 →
        ∃ regs', (∀ r : Fin 8, 4 ≤ r.1 → regs' r = regs r) ∧
          regs' 0 = BitVec.ofNat w (2 ^ (w - 1)) ∧
          DetExec prog (4 * rem + 3) { st with pc := pc₀ + 3, regs := regs } { st with pc := pc₀ + 8, regs := regs' } := by
    intro rem
    induction rem with
    | zero =>
      intro k hk regs hr0 hr1 hr2
      have hkw : k = w - 1 := by omega
      subst hkw
      let s0 : RAMState w := { st with pc := pc₀ + 3, regs := regs }
      have hsh : regs 0 <<< (regs 1).toNat = BitVec.ofNat w 0 := by
        rw [hr0, hr1, h1nat]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_toNat_ofNat_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
        rw [Nat.shiftLeft_eq, pow_one, show 2 ^ (w - 1) * 2 = 2 ^ w by rw [← pow_succ]; congr 1; omega]
        simp
      have d1 : DetExec prog 1 s0 { s0 with pc := pc₀ + 4, regs := Function.update regs 3 (BitVec.ofNat w 0) } := by
        have := detExec_plain_one (st := s0) hh (by simpa [s0] using hg3) rfl
        simpa [s0, stepPlain, hsh, add_assoc] using this
      let s1 : RAMState w := { s0 with pc := pc₀ + 4, regs := Function.update regs 3 (BitVec.ofNat w 0) }
      have d2 : DetExec prog 1 s1 { s1 with pc := pc₀ + 5 } := by
        have hge : ¬ (s1.regs 2).toNat < (s1.regs 3).toNat := by
          simp [s1, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3), hr2, h0nat]
        have := detExec_branchLt_false (st := s1) hh (by simpa [s1] using hg4) hge
        simpa [s1, add_assoc] using this
      let s2 : RAMState w := { s1 with pc := pc₀ + 5 }
      have d3 : DetExec prog 1 s2 { s2 with pc := pc₀ + 8 } := by
        have hlt : (s2.regs 2).toNat < (s2.regs 1).toNat := by
          simp [s2, s1, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 8) ≠ 3), hr2, hr1, h0nat, h1nat]
        exact detExec_branchLt_true (st := s2) hh (by simpa [s2, s1] using hg5) hlt
      refine ⟨s1.regs, fun r hr => ?_, ?_, (d1.trans d2).trans d3⟩
      · simp [s1, Function.update_of_ne (show r ≠ 3 from fun h => by subst h; omega)]
      · simp [s1, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 3), hr0]
    | succ rem ih =>
      intro k hk regs hr0 hr1 hr2
      let s0 : RAMState w := { st with pc := pc₀ + 3, regs := regs }
      have hsh : regs 0 <<< (regs 1).toNat = BitVec.ofNat w (2 ^ (k + 1)) := by
        rw [hr0, hr1, h1nat]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_toNat_ofNat_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)),
            bv_toNat_ofNat_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)),
            Nat.shiftLeft_eq, pow_one, ← pow_succ,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
      have d1 : DetExec prog 1 s0 { s0 with pc := pc₀ + 4, regs := Function.update regs 3 (BitVec.ofNat w (2 ^ (k + 1))) } := by
        have := detExec_plain_one (st := s0) hh (by simpa [s0] using hg3) rfl
        simpa [s0, stepPlain, hsh, add_assoc] using this
      let s1 : RAMState w := { s0 with pc := pc₀ + 4, regs := Function.update regs 3 (BitVec.ofNat w (2 ^ (k + 1))) }
      have d2 : DetExec prog 1 s1 { s1 with pc := pc₀ + 6 } := by
        have hlt : (s1.regs 2).toNat < (s1.regs 3).toNat := by
          have hklt : 2 ^ (k + 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
          simp only [s1, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3), Function.update_self,
            hr2, h0nat, bv_toNat_ofNat_lt hklt]
          exact Nat.pow_pos (by norm_num)
        exact detExec_branchLt_true (st := s1) hh (by simpa [s1] using hg4) hlt
      let s2 : RAMState w := { s1 with pc := pc₀ + 6 }
      let regsNext := Function.update s1.regs 0 (BitVec.ofNat w (2 ^ (k + 1)))
      have d3 : DetExec prog 1 s2 { st with pc := pc₀ + 7, regs := regsNext } := by
        have hadd : s2.regs 3 + s2.regs 2 = BitVec.ofNat w (2 ^ (k + 1)) := by
          simp [s2, s1, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3), hr2]
        have h1 := detExec_plain_one (st := s2) hh (by simpa [s2] using hg6) rfl
        have hst : stepPlain (.add 0 3 2) s2 = { st with pc := pc₀ + 7, regs := regsNext } := by
          simp only [stepPlain, hadd]
          cases st; simp [s2, s1, s0, regsNext, add_assoc]
        rwa [hst] at h1
      let s3 : RAMState w := { st with pc := pc₀ + 7, regs := regsNext }
      have d4 : DetExec prog 1 s3 { st with pc := pc₀ + 3, regs := regsNext } := by
        have hlt : (s3.regs 2).toNat < (s3.regs 1).toNat := by
          simp [s3, regsNext, s1, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0),
            Function.update_of_ne (by decide : (1 : Fin 8) ≠ 3), hr2, hr1, h0nat, h1nat]
        exact detExec_branchLt_true (st := s3) hh (by simpa [s3] using hg7) hlt
      obtain ⟨regs', hpres', hr0', drest⟩ := ih (k + 1) (by omega) regsNext
        (by simp [regsNext])
        (by simp [regsNext, s1, Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0),
          Function.update_of_ne (by decide : (1 : Fin 8) ≠ 3), hr1])
        (by simp [regsNext, s1, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 8) ≠ 3), hr2])
      refine ⟨regs', fun r hr => ?_, hr0', ?_⟩
      · rw [hpres' r hr]
        simp [regsNext, s1, Function.update_of_ne (show r ≠ 0 from fun h => by subst h; omega),
          Function.update_of_ne (show r ≠ 3 from fun h => by subst h; omega)]
      · have htot := (((d1.trans d2).trans d3).trans d4).trans drest
        rwa [show 1 + 1 + 1 + 1 + (4 * rem + 3) = 4 * (rem + 1) + 3 by omega] at htot
  let stI := execPlain [.loadImm 0 1, .loadImm 1 1, .loadImm 2 0] st
  have hstI_eq : stI = { st with pc := pc₀ + 3, regs := stI.regs } := by
    simp [stI, execPlain, stepPlain, hpc]
  obtain ⟨regs', hpres', hr0', dLoop⟩ := hloop (w - 1) 0 (by omega) stI.regs
    (by simp [stI, execPlain, stepPlain])
    (by simp [stI, execPlain, stepPlain])
    (by simp [stI, execPlain, stepPlain])
  refine ⟨regs', fun r hr => ?_, hr0', ?_⟩
  · rw [hpres' r hr]
    simp [stI, execPlain, stepPlain,
      Function.update_of_ne (show r ≠ 0 from fun h => by subst h; omega),
      Function.update_of_ne (show r ≠ 1 from fun h => by subst h; omega),
      Function.update_of_ne (show r ≠ 2 from fun h => by subst h; omega)]
  · change DetExec prog 3 st stI at dInit
    rw [hstI_eq] at dInit
    have htot := dInit.trans dLoop
    rwa [show 3 + (4 * (w - 1) + 3) = 4 * w + 2 by omega] at htot

/-- Backward-copy loop: copies `n` words from `[src, src+n)` to `[dst, dst+n)` (overlap-safe when
`src ≤ dst` or disjoint!). Inputs: `r0 = src + n`, `r1 = dst + n`, `r2 = n`. Preserves `r6, r7`. -/
private def copyBackLoop (pc₀ : ℕ) : RAMProgram :=
  [ .loadImm 3 0,
    .loadImm 4 1,
    .branchLt 3 2 (pc₀ + 4),
    .branchLt 3 4 (pc₀ + 10),
    .sub 0 0 4,
    .sub 1 1 4,
    .sub 2 2 4,
    .loadMem 5 0,
    .storeMem 1 5,
    .branchLt 3 4 (pc₀ + 2) ]

private lemma detExec_copyBackLoop {w : ℕ} (hw : 2 ≤ w) {prog : RAMProgram} {pc₀ src dst n : ℕ}
    (hAt : progAt prog pc₀ (copyBackLoop pc₀))
    (hsafe : src ≤ dst ∨ dst + n ≤ src)
    (hsrc : src + n < 2 ^ w) (hdst : dst + n < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr0 : st.regs 0 = BitVec.ofNat w (src + n))
    (hr1 : st.regs 1 = BitVec.ofNat w (dst + n))
    (hr2 : st.regs 2 = BitVec.ofNat w n) :
    ∃ regs', regs' 6 = st.regs 6 ∧ regs' 7 = st.regs 7 ∧
      DetExec prog (7 * n + 4) st
        { st with
          pc := pc₀ + 10
          regs := regs'
          mem := fun a => if dst ≤ a ∧ a < dst + n then st.mem (src + (a - dst)) else st.mem a } := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hg2 : prog[pc₀ + 2]? = some (.branchLt 3 2 (pc₀ + 4)) := progAt_getElem? hAt (by simp [copyBackLoop]) _ rfl
  have hg3 : prog[pc₀ + 3]? = some (.branchLt 3 4 (pc₀ + 10)) := progAt_getElem? hAt (by simp [copyBackLoop]) _ rfl
  have hg9 : prog[pc₀ + 9]? = some (.branchLt 3 4 (pc₀ + 2)) := progAt_getElem? hAt (by simp [copyBackLoop]) _ rfl
  have dInit := detExec_plainSeq [.loadImm 3 0, .loadImm 4 1]
    (progAt_split (p₁ := [.loadImm 3 0, .loadImm 4 1])
      (p₂ := [.branchLt 3 2 (pc₀ + 4), .branchLt 3 4 (pc₀ + 10), .sub 0 0 4, .sub 1 1 4,
              .sub 2 2 4, .loadMem 5 0, .storeMem 1 5, .branchLt 3 4 (pc₀ + 2)]) hAt).1
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl) st hpc hh
  have hloop : ∀ (k : ℕ), k ≤ n →
      ∀ (regs : Fin 8 → BitVec w) (mem : ℕ → BitVec w),
        regs 0 = BitVec.ofNat w (src + k) → regs 1 = BitVec.ofNat w (dst + k) →
        regs 2 = BitVec.ofNat w k → regs 3 = BitVec.ofNat w 0 → regs 4 = BitVec.ofNat w 1 →
        (∀ i < k, mem (src + i) = st.mem (src + i)) →
        (∀ a, mem a = if dst + k ≤ a ∧ a < dst + n then st.mem (src + (a - dst)) else
            if dst ≤ a ∧ a < dst + k then mem a else st.mem a) →
        ∃ regs', regs' 6 = regs 6 ∧ regs' 7 = regs 7 ∧
          DetExec prog (7 * k + 2) { st with pc := pc₀ + 2, regs := regs, mem := mem }
            { st with
              pc := pc₀ + 10
              regs := regs'
              mem := fun a => if dst ≤ a ∧ a < dst + n then st.mem (src + (a - dst)) else st.mem a } := by
    intro k
    induction k with
    | zero =>
      intro _ regs mem _ _ hr2' hr3' hr4' _ hmem
      let s0 : RAMState w := { st with pc := pc₀ + 2, regs := regs, mem := mem }
      have d1 : DetExec prog 1 s0 { s0 with pc := pc₀ + 3 } := by
        have hge : ¬ (s0.regs 3).toNat < (s0.regs 2).toNat := by simp [s0, hr3', hr2', h0nat]
        have := detExec_branchLt_false (st := s0) hh (by simpa [s0] using hg2) hge
        simpa [s0, add_assoc] using this
      let s1 : RAMState w := { s0 with pc := pc₀ + 3 }
      have d2 : DetExec prog 1 s1 { s1 with pc := pc₀ + 10 } := by
        have hlt : (s1.regs 3).toNat < (s1.regs 4).toNat := by simp [s1, s0, hr3', hr4', h0nat, h1nat]
        exact detExec_branchLt_true (st := s1) hh (by simpa [s1, s0] using hg3) hlt
      have hmem_eq : mem = fun a => if dst ≤ a ∧ a < dst + n then st.mem (src + (a - dst)) else st.mem a := by
        funext a; have h0 := hmem a; simp only [add_zero, Nat.not_lt_zero, and_false, ite_false] at h0 ⊢
        by_cases h : dst ≤ a ∧ a < dst + n
        · simp [h] at h0 ⊢; exact h0
        · have hnd : ¬ (dst ≤ a ∧ a < dst) := by omega
          simpa [h, hnd] using h0
      refine ⟨regs, rfl, rfl, ?_⟩
      simpa [s1, s0, hmem_eq] using d1.trans d2
    | succ k ih =>
      intro hkn regs mem hr0' hr1' hr2' hr3' hr4' hsrc_ok hmem
      let s0 : RAMState w := { st with pc := pc₀ + 2, regs := regs, mem := mem }
      have d1 : DetExec prog 1 s0 { s0 with pc := pc₀ + 4 } := by
        have hlt : (s0.regs 3).toNat < (s0.regs 2).toNat := by
          rw [show s0.regs 3 = BitVec.ofNat w 0 from hr3', show s0.regs 2 = BitVec.ofNat w (k + 1) from hr2',
              h0nat, bv_toNat_ofNat_lt (by omega)]; omega
        exact detExec_branchLt_true (st := s0) hh (by simpa [s0] using hg2) hlt
      let body : RAMProgram := [.sub 0 0 4, .sub 1 1 4, .sub 2 2 4, .loadMem 5 0, .storeMem 1 5]
      have hbodyAt : progAt prog (pc₀ + 4) body := fun i hi => by
        have := hAt (4 + i) (by simp [body, copyBackLoop] at hi ⊢; omega)
        rw [← add_assoc] at this; rw [this]
        simp [body] at hi; interval_cases i <;> rfl
      have dBody := detExec_plainSeq body hbodyAt
        (by intro i hi; simp [body] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
        { s0 with pc := pc₀ + 4 } rfl hh
      let sB := execPlain body { s0 with pc := pc₀ + 4 }
      have hsub0 : BitVec.ofNat w (src + (k + 1)) - BitVec.ofNat w 1 = BitVec.ofNat w (src + k) := by
        rw [← add_assoc]; simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := src + k + 1) (b := 1) (by omega) (by omega)
      have hsub1 : BitVec.ofNat w (dst + (k + 1)) - BitVec.ofNat w 1 = BitVec.ofNat w (dst + k) := by
        rw [← add_assoc]; simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := dst + k + 1) (b := 1) (by omega) (by omega)
      have hsub2 : BitVec.ofNat w (k + 1) - BitVec.ofNat w 1 = BitVec.ofNat w k := by
        simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := k + 1) (b := 1) (by omega) (by omega)
      have hsB_props :
          sB.pc = pc₀ + 9 ∧ sB.halted = false ∧
          sB.regs 0 = BitVec.ofNat w (src + k) ∧ sB.regs 1 = BitVec.ofNat w (dst + k) ∧
          sB.regs 2 = BitVec.ofNat w k ∧ sB.regs 3 = BitVec.ofNat w 0 ∧ sB.regs 4 = BitVec.ofNat w 1 ∧
          sB.regs 6 = regs 6 ∧ sB.regs 7 = regs 7 ∧
          sB.mem = Function.update mem (dst + k) (mem (src + k)) := by
        refine ⟨by simp [sB, body, execPlain, stepPlain],
          by simp [sB, body, execPlain, stepPlain, s0, hh],
          by simp [sB, body, execPlain, stepPlain, s0, hr0', hr4', hsub0],
          by simp [sB, body, execPlain, stepPlain, s0, hr1', hr4', hsub1],
          by simp [sB, body, execPlain, stepPlain, s0, hr2', hr4', hsub2],
          by simp [sB, body, execPlain, stepPlain, s0, hr3'],
          by simp [sB, body, execPlain, stepPlain, s0, hr4'],
          by simp [sB, body, execPlain, stepPlain, s0],
          by simp [sB, body, execPlain, stepPlain, s0], ?_⟩
        simp only [sB, body, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, s0,
          hr0', hr1', hr2', hr4', hsub0, hsub1, hsub2,
          Function.update_self, Function.update_of_ne (by decide : (4 : Fin 8) ≠ 0),
          Function.update_of_ne (by decide : (4 : Fin 8) ≠ 1),
          Function.update_of_ne (by decide : (4 : Fin 8) ≠ 2),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0),
          Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 8) ≠ 5),
          bv_toNat_ofNat_lt (show src + k < 2 ^ w by omega),
          bv_toNat_ofNat_lt (show dst + k < 2 ^ w by omega)]
      obtain ⟨hBpc, hBh, hBr0, hBr1, hBr2, hBr3, hBr4, hBr6, hBr7, hBmem⟩ := hsB_props
      have dBack : DetExec prog 1 sB { sB with pc := pc₀ + 2 } := by
        have hlt : (sB.regs 3).toNat < (sB.regs 4).toNat := by simp [hBr3, hBr4, h0nat, h1nat]
        exact detExec_branchLt_true hBh (by rw [hBpc]; exact hg9) hlt
      have hsrc_next : ∀ i < k, sB.mem (src + i) = st.mem (src + i) := fun i hi => by
        rw [hBmem]
        have hne : src + i ≠ dst + k := by rcases hsafe with h | h <;> omega
        rw [Function.update_of_ne hne]; exact hsrc_ok i (by omega)
      have hmem_next : ∀ a, sB.mem a = if dst + k ≤ a ∧ a < dst + n then st.mem (src + (a - dst)) else
          if dst ≤ a ∧ a < dst + k then sB.mem a else st.mem a := fun a => by
        rw [hBmem]
        by_cases ha : a = dst + k
        · subst ha
          rw [Function.update_self, if_pos (by omega), show dst + k - dst = k by omega]
          exact hsrc_ok k (by omega)
        · rw [Function.update_of_ne ha]
          have h0 := hmem a
          by_cases h1 : dst + k ≤ a ∧ a < dst + n
          · have h1' : dst + (k + 1) ≤ a ∧ a < dst + n := by omega
            simpa [h1, h1'] using h0
          · by_cases h2 : dst ≤ a ∧ a < dst + k
            · simp [h1, h2]
            · have h1' : ¬ (dst + (k + 1) ≤ a ∧ a < dst + n) := by omega
              have h2' : ¬ (dst ≤ a ∧ a < dst + (k + 1)) := by omega
              simpa [h1, h2, h1', h2'] using h0
      have hsB_eq : { sB with pc := pc₀ + 2 } = { st with pc := pc₀ + 2, regs := sB.regs, mem := sB.mem } := by
        cases st; simp [sB, body, execPlain, stepPlain, s0]
      rw [hsB_eq] at dBack
      obtain ⟨regs', h6', h7', dRest⟩ := ih (by omega) sB.regs sB.mem hBr0 hBr1 hBr2 hBr3 hBr4 hsrc_next hmem_next
      refine ⟨regs', h6'.trans hBr6, h7'.trans hBr7, ?_⟩
      have htot := ((d1.trans dBody).trans dBack).trans dRest
      rwa [show 1 + body.length + 1 + (7 * k + 2) = 7 * (k + 1) + 2 by simp [body]; omega] at htot
  let stI := execPlain [.loadImm 3 0, .loadImm 4 1] st
  have hstI_eq : stI = { st with pc := pc₀ + 2, regs := stI.regs, mem := st.mem } := by
    simp [stI, execPlain, stepPlain, hpc]
  change DetExec prog 2 st stI at dInit
  rw [hstI_eq] at dInit
  obtain ⟨regs', h6', h7', dLoop⟩ := hloop n le_rfl stI.regs st.mem
    (by simp [stI, execPlain, stepPlain, hr0])
    (by simp [stI, execPlain, stepPlain, hr1])
    (by simp [stI, execPlain, stepPlain, hr2])
    (by simp [stI, execPlain, stepPlain])
    (by simp [stI, execPlain, stepPlain])
    (fun _ _ => rfl)
    (fun a => by by_cases h : dst ≤ a ∧ a < dst + n <;> simp [h, show ¬ (dst + n ≤ a ∧ a < dst + n) by omega])
  refine ⟨regs', by simpa [stI, execPlain, stepPlain] using h6', by simpa [stI, execPlain, stepPlain] using h7', ?_⟩
  have htot := dInit.trans dLoop
  rwa [show 2 + (7 * n + 2) = 7 * n + 4 by omega] at htot

/-- Zero-fill loop: zeroes `mem[dst .. dst + n - 1]`. Inputs: `r0 = dst`, `r1 = n`. Preserves `r4..r7`. -/
private def zeroLoop (pc₀ : ℕ) : RAMProgram :=
  [ .loadImm 2 0,
    .loadImm 3 1,
    .branchLt 2 1 (pc₀ + 4),
    .branchLt 2 3 (pc₀ + 8),
    .storeMem 0 2,
    .add 0 0 3,
    .sub 1 1 3,
    .branchLt 2 3 (pc₀ + 2) ]

private lemma detExec_zeroLoop {w : ℕ} (hw : 2 ≤ w) {prog : RAMProgram} {pc₀ dst n : ℕ}
    (hAt : progAt prog pc₀ (zeroLoop pc₀))
    (hdst : dst + n < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr0 : st.regs 0 = BitVec.ofNat w dst) (hr1 : st.regs 1 = BitVec.ofNat w n) :
    ∃ regs', (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
      DetExec prog (5 * n + 4) st
        { st with
          pc := pc₀ + 8
          regs := regs'
          mem := fun a => if dst ≤ a ∧ a < dst + n then 0 else st.mem a } := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hg2 : prog[pc₀ + 2]? = some (.branchLt 2 1 (pc₀ + 4)) := progAt_getElem? hAt (by simp [zeroLoop]) _ rfl
  have hg3 : prog[pc₀ + 3]? = some (.branchLt 2 3 (pc₀ + 8)) := progAt_getElem? hAt (by simp [zeroLoop]) _ rfl
  have hg7 : prog[pc₀ + 7]? = some (.branchLt 2 3 (pc₀ + 2)) := progAt_getElem? hAt (by simp [zeroLoop]) _ rfl
  have dInit := detExec_plainSeq [.loadImm 2 0, .loadImm 3 1]
    (progAt_split (p₁ := [.loadImm 2 0, .loadImm 3 1])
      (p₂ := [.branchLt 2 1 (pc₀ + 4), .branchLt 2 3 (pc₀ + 8), .storeMem 0 2,
              .add 0 0 3, .sub 1 1 3, .branchLt 2 3 (pc₀ + 2)]) hAt).1
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl) st hpc hh
  have hloop : ∀ (rem : ℕ) (cur : ℕ), cur + rem = dst + n → dst ≤ cur →
      ∀ (regs : Fin 8 → BitVec w) (mem : ℕ → BitVec w),
        regs 0 = BitVec.ofNat w cur → regs 1 = BitVec.ofNat w rem →
        regs 2 = BitVec.ofNat w 0 → regs 3 = BitVec.ofNat w 1 →
        (∀ a, mem a = if dst ≤ a ∧ a < cur then 0 else st.mem a) →
        ∃ regs', (∀ r : Fin 8, 4 ≤ r.1 → regs' r = regs r) ∧
          DetExec prog (5 * rem + 2) { st with pc := pc₀ + 2, regs := regs, mem := mem }
            { st with
              pc := pc₀ + 8
              regs := regs'
              mem := fun a => if dst ≤ a ∧ a < dst + n then 0 else st.mem a } := by
    intro rem
    induction rem with
    | zero =>
      intro cur hcur _ regs mem _ hr1' hr2' hr3' hmem
      have hcur_eq : cur = dst + n := by omega
      subst hcur_eq
      let s0 : RAMState w := { st with pc := pc₀ + 2, regs := regs, mem := mem }
      have d1 : DetExec prog 1 s0 { s0 with pc := pc₀ + 3 } := by
        have hge : ¬ (s0.regs 2).toNat < (s0.regs 1).toNat := by simp [s0, hr2', hr1', h0nat]
        have := detExec_branchLt_false (st := s0) hh (by simpa [s0] using hg2) hge
        simpa [s0, add_assoc] using this
      let s1 : RAMState w := { s0 with pc := pc₀ + 3 }
      have d2 : DetExec prog 1 s1 { s1 with pc := pc₀ + 8 } := by
        have hlt : (s1.regs 2).toNat < (s1.regs 3).toNat := by simp [s1, s0, hr2', hr3', h0nat, h1nat]
        exact detExec_branchLt_true (st := s1) hh (by simpa [s1, s0] using hg3) hlt
      have hmem_eq : mem = fun a => if dst ≤ a ∧ a < dst + n then 0 else st.mem a := funext hmem
      refine ⟨regs, fun _ _ => rfl, ?_⟩
      simpa [s1, s0, hmem_eq] using d1.trans d2
    | succ rem ih =>
      intro cur hcur hdc regs mem hr0' hr1' hr2' hr3' hmem
      let s0 : RAMState w := { st with pc := pc₀ + 2, regs := regs, mem := mem }
      have d1 : DetExec prog 1 s0 { s0 with pc := pc₀ + 4 } := by
        have hlt : (s0.regs 2).toNat < (s0.regs 1).toNat := by
          rw [show s0.regs 2 = BitVec.ofNat w 0 from hr2', show s0.regs 1 = BitVec.ofNat w (rem + 1) from hr1',
              h0nat, bv_toNat_ofNat_lt (by omega)]; omega
        exact detExec_branchLt_true (st := s0) hh (by simpa [s0] using hg2) hlt
      let body : RAMProgram := [.storeMem 0 2, .add 0 0 3, .sub 1 1 3]
      have hbodyAt : progAt prog (pc₀ + 4) body := fun i hi => by
        have := hAt (4 + i) (by simp [body, zeroLoop] at hi ⊢; omega)
        rw [← add_assoc] at this; rw [this]
        simp [body] at hi; interval_cases i <;> rfl
      have dBody := detExec_plainSeq body hbodyAt
        (by intro i hi; simp [body] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
        { s0 with pc := pc₀ + 4 } rfl hh
      let sB := execPlain body { s0 with pc := pc₀ + 4 }
      have hsub1 : BitVec.ofNat w (rem + 1) - BitVec.ofNat w 1 = BitVec.ofNat w rem := by
        simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := rem + 1) (b := 1) (by omega) (by omega)
      have hsB_props :
          sB.pc = pc₀ + 7 ∧ sB.halted = false ∧
          sB.regs 0 = BitVec.ofNat w (cur + 1) ∧ sB.regs 1 = BitVec.ofNat w rem ∧
          sB.regs 2 = BitVec.ofNat w 0 ∧ sB.regs 3 = BitVec.ofNat w 1 ∧
          (∀ r : Fin 8, 4 ≤ r.1 → sB.regs r = regs r) ∧
          sB.mem = Function.update mem cur 0 := by
        refine ⟨by simp [sB, body, execPlain, stepPlain],
          by simp [sB, body, execPlain, stepPlain, s0, hh],
          by simp [sB, body, execPlain, stepPlain, s0, hr0', hr3', bv_ofNat_add],
          by simp [sB, body, execPlain, stepPlain, s0, hr1', hr3', hsub1],
          by simp [sB, body, execPlain, stepPlain, s0, hr2'],
          by simp [sB, body, execPlain, stepPlain, s0, hr3'],
          fun r hr => by
            simp [sB, body, execPlain, stepPlain, s0,
              Function.update_of_ne (show r ≠ 0 from fun h => by subst h; omega),
              Function.update_of_ne (show r ≠ 1 from fun h => by subst h; omega)], ?_⟩
        simp only [sB, body, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, s0,
          hr0', hr2', bv_toNat_ofNat_lt (show cur < 2 ^ w by omega)]
        rfl
      obtain ⟨hBpc, hBh, hBr0, hBr1, hBr2, hBr3, hBpres, hBmem⟩ := hsB_props
      have dBack : DetExec prog 1 sB { sB with pc := pc₀ + 2 } := by
        have hlt : (sB.regs 2).toNat < (sB.regs 3).toNat := by simp [hBr2, hBr3, h0nat, h1nat]
        exact detExec_branchLt_true hBh (by rw [hBpc]; exact hg7) hlt
      have hsB_eq : { sB with pc := pc₀ + 2 } = { st with pc := pc₀ + 2, regs := sB.regs, mem := sB.mem } := by
        cases st; simp [sB, body, execPlain, stepPlain, s0]
      rw [hsB_eq] at dBack
      have hmem_next : ∀ a, sB.mem a = if dst ≤ a ∧ a < cur + 1 then 0 else st.mem a := fun a => by
        rw [hBmem]
        by_cases ha : a = cur
        · subst ha; rw [Function.update_self, if_pos (by omega)]
        · rw [Function.update_of_ne ha, hmem a]
          by_cases h1 : dst ≤ a ∧ a < cur
          · simp only [if_pos h1, if_pos (show dst ≤ a ∧ a < cur + 1 by omega)]
          · simp only [if_neg h1, if_neg (show ¬ (dst ≤ a ∧ a < cur + 1) by omega)]
      obtain ⟨regs', hpres', dRest⟩ := ih (cur + 1) (by omega) (by omega) sB.regs sB.mem hBr0 hBr1 hBr2 hBr3 hmem_next
      refine ⟨regs', fun r hr => (hpres' r hr).trans (hBpres r hr), ?_⟩
      have htot := ((d1.trans dBody).trans dBack).trans dRest
      rwa [show 1 + body.length + 1 + (5 * rem + 2) = 5 * (rem + 1) + 2 by simp [body]; omega] at htot
  let stI := execPlain [.loadImm 2 0, .loadImm 3 1] st
  have hstI_eq : stI = { st with pc := pc₀ + 2, regs := stI.regs, mem := st.mem } := by
    simp [stI, execPlain, stepPlain, hpc]
  change DetExec prog 2 st stI at dInit
  rw [hstI_eq] at dInit
  obtain ⟨regs', hpres', dLoop⟩ := hloop n dst (by omega) le_rfl stI.regs st.mem
    (by simp [stI, execPlain, stepPlain, hr0])
    (by simp [stI, execPlain, stepPlain, hr1])
    (by simp [stI, execPlain, stepPlain])
    (by simp [stI, execPlain, stepPlain])
    (fun a => by simp [show ¬ (dst ≤ a ∧ a < dst) by omega])
  refine ⟨regs', fun r hr => by
    rw [hpres' r hr]
    simp [stI, execPlain, stepPlain,
      Function.update_of_ne (show r ≠ 2 from fun h => by subst h; omega),
      Function.update_of_ne (show r ≠ 3 from fun h => by subst h; omega)], ?_⟩
  have htot := dInit.trans dLoop
  rwa [show 2 + (5 * n + 2) = 5 * n + 4 by omega] at htot

/-- Repeated-addition multiply modulo `p`: `r3 := (r0 * r1) % r2`, preserving `r0, r2, r6, r7, mem`. -/
private def mulModP (pc₀ : ℕ) : RAMProgram :=
  [ .loadImm 3 0,
    .loadImm 4 0,
    .loadImm 5 1,
    .branchLt 4 1 (pc₀ + 5),
    .branchLt 4 5 (pc₀ + 10),
    .add 3 3 0,
    .branchLt 3 2 (pc₀ + 8),
    .sub 3 3 2,
    .sub 1 1 5,
    .branchLt 4 5 (pc₀ + 3) ]

private lemma detExec_mulModP {w : ℕ} (hw : 2 ≤ w) {prog : RAMProgram} {pc₀ p a b : ℕ}
    (hAt : progAt prog pc₀ (mulModP pc₀))
    (hp2 : 2 * p < 2 ^ w) (ha : a < p) (hb : b < p)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr0 : st.regs 0 = BitVec.ofNat w a)
    (hr1 : st.regs 1 = BitVec.ofNat w b)
    (hr2 : st.regs 2 = BitVec.ofNat w p) :
    ∃ steps regs', steps ≤ 6 * b + 5 ∧
      regs' 3 = BitVec.ofNat w ((a * b) % p) ∧
      regs' 6 = st.regs 6 ∧ regs' 7 = st.regs 7 ∧
      DetExec prog steps st { st with pc := pc₀ + 10, regs := regs' } := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hg3 : prog[pc₀ + 3]? = some (.branchLt 4 1 (pc₀ + 5)) := progAt_getElem? hAt (by simp [mulModP]) _ rfl
  have hg4 : prog[pc₀ + 4]? = some (.branchLt 4 5 (pc₀ + 10)) := progAt_getElem? hAt (by simp [mulModP]) _ rfl
  have hg5 : prog[pc₀ + 5]? = some (.add 3 3 0) := progAt_getElem? hAt (by simp [mulModP]) _ rfl
  have hg6 : prog[pc₀ + 6]? = some (.branchLt 3 2 (pc₀ + 8)) := progAt_getElem? hAt (by simp [mulModP]) _ rfl
  have hg7 : prog[pc₀ + 7]? = some (.sub 3 3 2) := progAt_getElem? hAt (by simp [mulModP]) _ rfl
  have hg8 : prog[pc₀ + 8]? = some (.sub 1 1 5) := progAt_getElem? hAt (by simp [mulModP]) _ rfl
  have hg9 : prog[pc₀ + 9]? = some (.branchLt 4 5 (pc₀ + 3)) := progAt_getElem? hAt (by simp [mulModP]) _ rfl
  have dInit := detExec_plainSeq [.loadImm 3 0, .loadImm 4 0, .loadImm 5 1]
    (progAt_split (p₁ := [.loadImm 3 0, .loadImm 4 0, .loadImm 5 1])
      (p₂ := [.branchLt 4 1 (pc₀ + 5), .branchLt 4 5 (pc₀ + 10), .add 3 3 0,
              .branchLt 3 2 (pc₀ + 8), .sub 3 3 2, .sub 1 1 5, .branchLt 4 5 (pc₀ + 3)]) hAt).1
    (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl) st hpc hh
  have hloop : ∀ (rem : ℕ) (prod : ℕ), rem < p → prod < p →
      ∀ (regs : Fin 8 → BitVec w),
        regs 0 = BitVec.ofNat w a → regs 1 = BitVec.ofNat w rem → regs 2 = BitVec.ofNat w p →
        regs 3 = BitVec.ofNat w prod → regs 4 = BitVec.ofNat w 0 → regs 5 = BitVec.ofNat w 1 →
        ∃ steps regs', steps ≤ 6 * rem + 2 ∧
          regs' 3 = BitVec.ofNat w ((prod + a * rem) % p) ∧
          regs' 6 = regs 6 ∧ regs' 7 = regs 7 ∧
          DetExec prog steps { st with pc := pc₀ + 3, regs := regs } { st with pc := pc₀ + 10, regs := regs' } := by
    intro rem
    induction rem with
    | zero =>
      intro prod _ hprod regs _ hr1' _ hr3' hr4' hr5'
      let s0 : RAMState w := { st with pc := pc₀ + 3, regs := regs }
      have d1 : DetExec prog 1 s0 { s0 with pc := pc₀ + 4 } := by
        have hge : ¬ (s0.regs 4).toNat < (s0.regs 1).toNat := by simp [s0, hr4', hr1', h0nat]
        have := detExec_branchLt_false (st := s0) hh (by simpa [s0] using hg3) hge
        simpa [s0, add_assoc] using this
      let s1 : RAMState w := { s0 with pc := pc₀ + 4 }
      have d2 : DetExec prog 1 s1 { s1 with pc := pc₀ + 10 } := by
        have hlt : (s1.regs 4).toNat < (s1.regs 5).toNat := by simp [s1, s0, hr4', hr5', h0nat, h1nat]
        exact detExec_branchLt_true (st := s1) hh (by simpa [s1, s0] using hg4) hlt
      refine ⟨2, regs, by omega, ?_, rfl, rfl, d1.trans d2⟩
      rw [hr3']; simp [Nat.mod_eq_of_lt hprod]
    | succ rem ih =>
      intro prod hrem hprod regs hr0' hr1' hr2' hr3' hr4' hr5'
      let s0 : RAMState w := { st with pc := pc₀ + 3, regs := regs }
      have d1 : DetExec prog 1 s0 { s0 with pc := pc₀ + 5 } := by
        have hlt : (s0.regs 4).toNat < (s0.regs 1).toNat := by
          rw [show s0.regs 4 = BitVec.ofNat w 0 from hr4', show s0.regs 1 = BitVec.ofNat w (rem + 1) from hr1',
              h0nat, bv_toNat_ofNat_lt (by omega)]; omega
        exact detExec_branchLt_true (st := s0) hh (by simpa [s0] using hg3) hlt
      let s1 : RAMState w := { s0 with pc := pc₀ + 5 }
      let regsA := Function.update regs 3 (BitVec.ofNat w (prod + a))
      have d2 : DetExec prog 1 s1 { st with pc := pc₀ + 6, regs := regsA } := by
        have := detExec_plain_one (st := s1) hh (by simpa [s1] using hg5) rfl
        simpa [s1, s0, regsA, stepPlain, hr3', hr0', bv_ofNat_add, add_assoc] using this
      let s2 : RAMState w := { st with pc := pc₀ + 6, regs := regsA }
      let prod' := (prod + a) % p
      have hprod'_lt : prod' < p := Nat.mod_lt _ (by omega)
      have hbrStep : ∃ kB regsB, kB ≤ 2 ∧
          regsB 0 = BitVec.ofNat w a ∧ regsB 1 = BitVec.ofNat w (rem + 1) ∧
          regsB 2 = BitVec.ofNat w p ∧ regsB 3 = BitVec.ofNat w prod' ∧
          regsB 4 = BitVec.ofNat w 0 ∧ regsB 5 = BitVec.ofNat w 1 ∧
          regsB 6 = regs 6 ∧ regsB 7 = regs 7 ∧
          DetExec prog kB s2 { st with pc := pc₀ + 8, regs := regsB } := by
        by_cases hlt : prod + a < p
        · have hbr : (s2.regs 3).toNat < (s2.regs 2).toNat := by
            simp [s2, regsA, hr2', bv_toNat_ofNat_lt (show prod + a < 2 ^ w by omega),
              bv_toNat_ofNat_lt (show p < 2 ^ w by omega), hlt]
          have db := detExec_branchLt_true (st := s2) hh (by simpa [s2] using hg6) hbr
          refine ⟨1, regsA, by omega, by simp [regsA, hr0'], by simp [regsA, hr1'], by simp [regsA, hr2'],
            by simp [regsA, prod', Nat.mod_eq_of_lt hlt], by simp [regsA, hr4'], by simp [regsA, hr5'],
            by simp [regsA], by simp [regsA], db⟩
        · have hbr : ¬ (s2.regs 3).toNat < (s2.regs 2).toNat := by
            simp [s2, regsA, hr2', bv_toNat_ofNat_lt (show prod + a < 2 ^ w by omega),
              bv_toNat_ofNat_lt (show p < 2 ^ w by omega), hlt]
          have db1 : DetExec prog 1 s2 { s2 with pc := pc₀ + 7 } := by
            have := detExec_branchLt_false (st := s2) hh (by simpa [s2] using hg6) hbr
            simpa [s2, add_assoc] using this
          let regsB := Function.update regsA 3 (BitVec.ofNat w (prod + a - p))
          have hsub : BitVec.ofNat w (prod + a) - BitVec.ofNat w p = BitVec.ofNat w (prod + a - p) :=
            bv_ofNat_sub (by omega) (by omega)
          have hmod : prod' = prod + a - p := by
            dsimp only [prod']
            have he : prod + a = p + (prod + a - p) := by omega
            conv_lhs => rw [he]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have db2 : DetExec prog 1 { s2 with pc := pc₀ + 7 } { st with pc := pc₀ + 8, regs := regsB } := by
            have := detExec_plain_one (st := { s2 with pc := pc₀ + 7 }) hh (by simpa using hg7) rfl
            simpa [s2, regsB, regsA, stepPlain, hr2', hsub, add_assoc] using this
          refine ⟨2, regsB, by omega, by simp [regsB, regsA, hr0'], by simp [regsB, regsA, hr1'],
            by simp [regsB, regsA, hr2'], by simp [regsB, hmod], by simp [regsB, regsA, hr4'],
            by simp [regsB, regsA, hr5'], by simp [regsB, regsA], by simp [regsB, regsA], db1.trans db2⟩
      obtain ⟨kB, regsB, hkB, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, dBr⟩ := hbrStep
      let s3 : RAMState w := { st with pc := pc₀ + 8, regs := regsB }
      let regsC := Function.update regsB 1 (BitVec.ofNat w rem)
      have hsubR : BitVec.ofNat w (rem + 1) - BitVec.ofNat w 1 = BitVec.ofNat w rem := by
        simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := rem + 1) (b := 1) (by omega) (by omega)
      have dSub : DetExec prog 1 s3 { st with pc := pc₀ + 9, regs := regsC } := by
        have := detExec_plain_one (st := s3) hh (by simpa [s3] using hg8) rfl
        simpa [s3, regsC, stepPlain, hB1, hB5, hsubR, add_assoc] using this
      let s4 : RAMState w := { st with pc := pc₀ + 9, regs := regsC }
      have dBack : DetExec prog 1 s4 { st with pc := pc₀ + 3, regs := regsC } := by
        have hlt : (s4.regs 4).toNat < (s4.regs 5).toNat := by simp [s4, regsC, hB4, hB5, h0nat, h1nat]
        exact detExec_branchLt_true (st := s4) hh (by simpa [s4] using hg9) hlt
      obtain ⟨kRest, regs', hkRest, h3', h6', h7', dRest⟩ := ih prod' (by omega) hprod'_lt regsC
        (by simp [regsC, hB0]) (by simp [regsC]) (by simp [regsC, hB2]) (by simp [regsC, hB3])
        (by simp [regsC, hB4]) (by simp [regsC, hB5])
      have hmod_eq : (prod' + a * rem) % p = (prod + a * (rem + 1)) % p := by
        dsimp only [prod']
        rw [Nat.mod_add_mod, show prod + a + a * rem = prod + a * (rem + 1) by ring]
      refine ⟨1 + 1 + kB + 1 + 1 + kRest, regs', by omega, by rwa [hmod_eq] at h3',
        by simpa [regsC, hB6] using h6', by simpa [regsC, hB7] using h7',
        ((((d1.trans d2).trans dBr).trans dSub).trans dBack).trans dRest⟩
  let stI := execPlain [.loadImm 3 0, .loadImm 4 0, .loadImm 5 1] st
  have hstI_eq : stI = { st with pc := pc₀ + 3, regs := stI.regs } := by
    simp [stI, execPlain, stepPlain, hpc]
  change DetExec prog 3 st stI at dInit
  rw [hstI_eq] at dInit
  obtain ⟨kLoop, regs', hkLoop, h3', h6', h7', dLoop⟩ := hloop b 0 hb (by omega) stI.regs
    (by simp [stI, execPlain, stepPlain, hr0]) (by simp [stI, execPlain, stepPlain, hr1])
    (by simp [stI, execPlain, stepPlain, hr2]) (by simp [stI, execPlain, stepPlain])
    (by simp [stI, execPlain, stepPlain]) (by simp [stI, execPlain, stepPlain])
  refine ⟨3 + kLoop, regs', by omega, by simpa using h3',
    by simpa [stI, execPlain, stepPlain] using h6', by simpa [stI, execPlain, stepPlain] using h7', ?_⟩
  simpa using dInit.trans dLoop

/-- Emit one 10-word packet from `mem[SBase + 23 .. SBase + 31]` (word 9 is `0` and already zeroed
in `batchBuf`) into `mem[bitPos .. bitPos + 9*w - 1]`, updating `bitPos += 10*w` and `curPkts += 1`. -/
private def emitPkt (pc₀ : ℕ) : RAMProgram :=
  loadVar 0 12 ++                   -- +0..2:   r0 := bitPos
  [.loadImm 1 23,                   -- +3:      r1 := 23
   .add 6 7 1,                      -- +4:      outerLoop: r6 := SBase + fldIdx
   .loadMem 2 6] ++                 -- +5:      r2 := pkt[f]
  loadTape 3 7 ++                   -- +6..9:   r3 := w
  loadTape 4 18 ++                  -- +10..13: innerLoop: r4 := w - 1
  [.shl 5 2 4,                      -- +14:     r5 := val <<< (w - 1)
   .shr 5 5 4,                      -- +15:     r5 := bit0(val)
   .storeMem 0 5,                   -- +16:     mem[bitPos] := bit0
   .loadImm 4 1,                    -- +17:     r4 := 1
   .shr 2 2 4,                      -- +18:     val := val >>> 1
   .add 0 0 4,                      -- +19:     bitPos += 1
   .sub 3 3 4,                      -- +20:     remBits -= 1
   .loadImm 5 0,                    -- +21:     r5 := 0
   .branchLt 5 3 (pc₀ + 10),        -- +22:     if 0 < remBits goto innerLoop
   .loadImm 4 1,                    -- +23:     r4 := 1
   .add 1 1 4,                      -- +24:     fldIdx += 1
   .loadImm 5 32,                   -- +25:     r5 := 32
   .branchLt 1 5 (pc₀ + 4)] ++      -- +26:     if fldIdx < 32 goto outerLoop
  loadTape 4 7 ++                   -- +27..30: r4 := w
  [.add 0 0 4] ++                   -- +31:     bitPos += w (skip word 9, already 0)
  storeVar 12 0 ++                  -- +32..34: save bitPos
  loadVar 0 10 ++                   -- +35..37: r0 := curPkts
  [.loadImm 1 1,                    -- +38:     r1 := 1
   .add 0 0 1] ++                   -- +39:     curPkts += 1
  storeVar 10 0                     -- +40..42: save curPkts

private lemma emitPkt_length (pc₀ : ℕ) : (emitPkt pc₀).length = 43 := rfl

private lemma emitPkt_subAt {prog : RAMProgram} {pc₀ : ℕ}
    (hAt : progAt prog pc₀ (emitPkt pc₀)) (off : ℕ) (sub : RAMProgram) (hle : off + sub.length ≤ 43)
    (hsub : ∀ i (hi : i < sub.length), (emitPkt pc₀)[off + i]'(by rw [emitPkt_length]; omega) = sub[i]) :
    progAt prog (pc₀ + off) sub := by
  intro i hi
  have := hAt (off + i) (by rw [emitPkt_length]; omega)
  rw [← add_assoc] at this; rw [this, hsub i hi]

private lemma emitPkt_inner {w : ℕ} (hw : 4 ≤ w) {prog : RAMProgram}
    {pc₀ SBase memBound pos fld : ℕ} (word : BitVec w)
    (hAt : progAt prog pc₀ (emitPkt pc₀))
    (hDisj1 : memBound + 19 ≤ SBase)
    (hposS : SBase + 32 ≤ pos) (hposB : pos + w < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (regs : Fin 8 → BitVec w) (mem : ℕ → BitVec w)
    (hr0 : regs 0 = BitVec.ofNat w pos) (hr1 : regs 1 = BitVec.ofNat w fld)
    (hr2 : regs 2 = word) (hr3 : regs 3 = BitVec.ofNat w w)
    (hr7 : regs 7 = BitVec.ofNat w SBase)
    (hmB : mem SBase = BitVec.ofNat w memBound)
    (hmW1 : mem (memBound + 18) = BitVec.ofNat w (w - 1)) :
    ∃ regs', regs' 0 = BitVec.ofNat w (pos + w) ∧ regs' 1 = BitVec.ofNat w fld ∧
      regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog (13 * w) { st with pc := pc₀ + 10, regs := regs, mem := mem }
        { st with
          pc := pc₀ + 23
          regs := regs'
          mem := fun a => if pos ≤ a ∧ a < pos + w then
            if word.getLsbD (a - pos) then BitVec.ofNat w 1 else 0 else mem a } := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hLTAt : progAt prog (pc₀ + 10) (loadTape 4 18) :=
    emitPkt_subAt hAt 10 (loadTape 4 18) (by simp [loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl)
  let body8 : RAMProgram :=
    [.shl 5 2 4, .shr 5 5 4, .storeMem 0 5, .loadImm 4 1, .shr 2 2 4, .add 0 0 4, .sub 3 3 4, .loadImm 5 0]
  have hB8At : progAt prog (pc₀ + 14) body8 :=
    emitPkt_subAt hAt 14 body8 (by simp [body8]) (fun i hi => by simp [body8] at hi; interval_cases i <;> rfl)
  have hBr22 : prog[pc₀ + 22]? = some (.branchLt 5 3 (pc₀ + 10)) :=
    progAt_getElem? hAt (by rw [emitPkt_length]; omega) _ rfl
  have hbitLoop : ∀ (rem : ℕ) (b : ℕ), b + rem = w → 1 ≤ rem →
      ∀ (rI : Fin 8 → BitVec w) (mI : ℕ → BitVec w),
        rI 0 = BitVec.ofNat w (pos + b) → rI 1 = BitVec.ofNat w fld →
        rI 2 = word >>> b → rI 3 = BitVec.ofNat w rem → rI 7 = BitVec.ofNat w SBase →
        (∀ a, mI a = if pos ≤ a ∧ a < pos + b then
          if word.getLsbD (a - pos) then BitVec.ofNat w 1 else 0 else mem a) →
        ∃ regs', regs' 0 = BitVec.ofNat w (pos + w) ∧ regs' 1 = BitVec.ofNat w fld ∧
          regs' 7 = BitVec.ofNat w SBase ∧
          DetExec prog (13 * rem) { st with pc := pc₀ + 10, regs := rI, mem := mI }
            { st with
              pc := pc₀ + 23
              regs := regs'
              mem := fun a => if pos ≤ a ∧ a < pos + w then
                if word.getLsbD (a - pos) then BitVec.ofNat w 1 else 0 else mem a } := by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ rem ih =>
      intro b hbw _ rI mI hr0' hr1' hr2' hr3' hr7I hmI
      have hmIB : mI SBase = BitVec.ofNat w memBound := by
        rw [hmI SBase, if_neg (by omega)]; exact hmB
      have hmIW1 : mI (memBound + 18) = BitVec.ofNat w (w - 1) := by
        rw [hmI (memBound + 18), if_neg (by omega)]; exact hmW1
      let s0 : RAMState w := { st with pc := pc₀ + 10, regs := rI, mem := mI }
      have dLT := detExec_loadTape (dst := 4) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
        hLTAt s0 rfl hh hr7I (by omega) hmIB (by omega)
      rw [show s0.mem (memBound + 18) = BitVec.ofNat w (w - 1) from hmIW1] at dLT
      let s1 : RAMState w :=
        { s0 with
          pc := pc₀ + 14
          regs := Function.update (Function.update rI 6 (BitVec.ofNat w (memBound + 18))) 4 (BitVec.ofNat w (w - 1)) }
      have dB8 := detExec_plainSeq body8 hB8At
        (by intro i hi; simp [body8] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        s1 rfl hh
      let s2 := execPlain body8 s1
      have hbit : ((word >>> b) <<< (w - 1)) >>> (w - 1) =
          if word.getLsbD b then BitVec.ofNat w 1 else 0 := by
        rw [bv_extract_lsb0 (by omega), bv_ushiftRight_getLsbD0]
      have hshr : (word >>> b) >>> 1 = word >>> (b + 1) := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp [BitVec.getLsbD_ushiftRight, add_comm, add_left_comm]
      have hsub : BitVec.ofNat w (rem + 1) - BitVec.ofNat w 1 = BitVec.ofNat w rem := by
        simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := rem + 1) (b := 1) (by omega) (by omega)
      have hw1_nat : (BitVec.ofNat w (w - 1)).toNat = w - 1 := bv_toNat_ofNat_lt (by omega)
      have hs2_props :
          s2.pc = pc₀ + 22 ∧ s2.halted = false ∧
          s2.regs 0 = BitVec.ofNat w (pos + (b + 1)) ∧ s2.regs 1 = BitVec.ofNat w fld ∧
          s2.regs 2 = word >>> (b + 1) ∧ s2.regs 3 = BitVec.ofNat w rem ∧
          s2.regs 5 = BitVec.ofNat w 0 ∧ s2.regs 7 = BitVec.ofNat w SBase ∧
          s2.mem = Function.update mI (pos + b) (if word.getLsbD b then BitVec.ofNat w 1 else 0) := by
        refine ⟨by simp [s2, body8, execPlain, stepPlain, s1],
          by simp [s2, body8, execPlain, stepPlain, s1, s0, hh],
          by simp [s2, body8, execPlain, stepPlain, s1, s0, hr0', bv_ofNat_add, add_assoc],
          by simp [s2, body8, execPlain, stepPlain, s1, s0, hr1'],
          by simp [s2, body8, execPlain, stepPlain, s1, s0, hr2', h1nat, hshr],
          by simp [s2, body8, execPlain, stepPlain, s1, s0, hr3', hsub],
          by simp [s2, body8, execPlain, stepPlain, s1],
          by simp [s2, body8, execPlain, stepPlain, s1, s0, hr7I], ?_⟩
        simp only [s2, body8, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, s1, s0,
          hr0', hr2', hw1_nat, hbit, bv_toNat_ofNat_lt (show pos + b < 2 ^ w by omega),
          Function.update_self, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 4),
          Function.update_of_ne (by decide : (2 : Fin 8) ≠ 6),
          Function.update_of_ne (by decide : (4 : Fin 8) ≠ 5),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 5),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 4),
          Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6)]
      obtain ⟨h2pc, h2h, h2r0, h2r1, h2r2, h2r3, h2r5, h2r7, h2mem⟩ := hs2_props
      have hm2 : ∀ a, s2.mem a = if pos ≤ a ∧ a < pos + (b + 1) then
          if word.getLsbD (a - pos) then BitVec.ofNat w 1 else 0 else mem a := fun a => by
        rw [h2mem]
        by_cases ha : a = pos + b
        · subst ha
          simp only [Function.update_self, show pos ≤ pos + b ∧ pos + b < pos + (b + 1) by omega,
            and_self, ite_true, show pos + b - pos = b by omega]
        · rw [Function.update_of_ne ha, hmI a]
          by_cases h1 : pos ≤ a ∧ a < pos + b
          · simp only [if_pos h1, if_pos (show pos ≤ a ∧ a < pos + (b + 1) by omega)]
          · simp only [if_neg h1, if_neg (show ¬ (pos ≤ a ∧ a < pos + (b + 1)) by omega)]
      cases rem with
      | zero =>
        have hge : ¬ (s2.regs 5).toNat < (s2.regs 3).toNat := by simp [h2r5, h2r3, h0nat]
        have dBr : DetExec prog 1 s2 { s2 with pc := pc₀ + 23 } := by
          have := detExec_branchLt_false h2h (by rw [h2pc]; exact hBr22) hge
          simpa [h2pc, add_assoc] using this
        have hbw' : b + 1 = w := by omega
        have hs_eq : { s2 with pc := pc₀ + 23 } =
            { st with
              pc := pc₀ + 23
              regs := s2.regs
              mem := fun a => if pos ≤ a ∧ a < pos + w then
                if word.getLsbD (a - pos) then BitVec.ofNat w 1 else 0 else mem a } := by
          cases st; simp only [RAMState.mk.injEq, true_and]
          refine ⟨funext fun a => by rw [hm2 a, hbw'],
            by simp [s2, body8, execPlain, stepPlain, s1, s0],
            by simp [s2, body8, execPlain, stepPlain, s1, s0]⟩
        rw [hs_eq] at dBr
        refine ⟨s2.regs, by rw [h2r0, hbw'], h2r1, h2r7, ?_⟩
        have htot := (dLT.trans (by simpa [s1, add_assoc] using dB8)).trans dBr
        simpa [body8] using htot
      | succ rem' =>
        have hlt : (s2.regs 5).toNat < (s2.regs 3).toNat := by
          rw [h2r5, h2r3, h0nat, bv_toNat_ofNat_lt (by omega)]; omega
        have dBr : DetExec prog 1 s2 { st with pc := pc₀ + 10, regs := s2.regs, mem := s2.mem } := by
          have := detExec_branchLt_true h2h (by rw [h2pc]; exact hBr22) hlt
          have hs_eq : { s2 with pc := pc₀ + 10 } = { st with pc := pc₀ + 10, regs := s2.regs, mem := s2.mem } := by
            cases st; simp [s2, body8, execPlain, stepPlain, s1, s0]
          rwa [hs_eq] at this
        obtain ⟨regs', h0', h1', h7', dRest⟩ := ih (b + 1) (by omega) (by omega) s2.regs s2.mem
          h2r0 h2r1 h2r2 h2r3 h2r7 hm2
        refine ⟨regs', h0', h1', h7', ?_⟩
        have htot := ((dLT.trans (by simpa [s1, add_assoc] using dB8)).trans dBr).trans dRest
        rwa [show 4 + body8.length + 1 + 13 * (rem' + 1) = 13 * (rem' + 2) by simp [body8]; omega] at htot
  exact hbitLoop w 0 (by omega) (by omega) regs mem (by simpa using hr0) hr1 (by simpa using hr2) hr3 hr7
    (fun a => by simp [show ¬ (pos ≤ a ∧ a < pos) by omega])

private lemma emitPkt_outer {w : ℕ} (hw : 4 ≤ w) {prog : RAMProgram}
    {pc₀ SBase memBound bitPos : ℕ} (pkt : Fin 10 → BitVec w)
    (hAt : progAt prog pc₀ (emitPkt pc₀))
    (hDisj1 : memBound + 19 ≤ SBase)
    (hDisj2 : SBase + 32 ≤ bitPos) (hBound : bitPos + 10 * w < 2 ^ w)
    (st : RAMState w) (hh : st.halted = false)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmW1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hpkt : ∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩)
    (regs0 : Fin 8 → BitVec w)
    (hr0 : regs0 0 = BitVec.ofNat w bitPos) (hr1 : regs0 1 = BitVec.ofNat w 23)
    (hr7 : regs0 7 = BitVec.ofNat w SBase) :
    ∃ regs', regs' 0 = BitVec.ofNat w (bitPos + 9 * w) ∧ regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog (9 * (13 * w + 10)) { st with pc := pc₀ + 4, regs := regs0 }
        { st with
          pc := pc₀ + 27
          regs := regs'
          mem := fun a => if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
            let d := a - bitPos
            if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
            then BitVec.ofNat w 1 else 0 else st.mem a } := by
  have hHeadAt : progAt prog (pc₀ + 4) [.add 6 7 1, .loadMem 2 6] :=
    emitPkt_subAt hAt 4 [.add 6 7 1, .loadMem 2 6] (by simp) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hWAt : progAt prog (pc₀ + 6) (loadTape 3 7) :=
    emitPkt_subAt hAt 6 (loadTape 3 7) (by simp [loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl)
  have hTailAt : progAt prog (pc₀ + 23) [.loadImm 4 1, .add 1 1 4, .loadImm 5 32] :=
    emitPkt_subAt hAt 23 [.loadImm 4 1, .add 1 1 4, .loadImm 5 32] (by simp) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hBr26 : prog[pc₀ + 26]? = some (.branchLt 1 5 (pc₀ + 4)) :=
    progAt_getElem? hAt (by rw [emitPkt_length]; omega) _ rfl
  have hloop : ∀ (rem : ℕ) (f : ℕ) (hf : f + rem = 9), 1 ≤ rem →
      ∀ (rO : Fin 8 → BitVec w) (mO : ℕ → BitVec w),
        rO 0 = BitVec.ofNat w (bitPos + f * w) → rO 1 = BitVec.ofNat w (23 + f) →
        rO 7 = BitVec.ofNat w SBase →
        (∀ a, mO a = if h : bitPos ≤ a ∧ a < bitPos + f * w then
          let d := a - bitPos
          if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by have : f * w ≤ 9 * w := Nat.mul_le_mul_right w (by omega); rw [mul_comm]; omega)⟩).getLsbD (d % w)
          then BitVec.ofNat w 1 else 0 else st.mem a) →
        ∃ regs', regs' 0 = BitVec.ofNat w (bitPos + 9 * w) ∧ regs' 7 = BitVec.ofNat w SBase ∧
          DetExec prog (rem * (13 * w + 10)) { st with pc := pc₀ + 4, regs := rO, mem := mO }
            { st with
              pc := pc₀ + 27
              regs := regs'
              mem := fun a => if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                let d := a - bitPos
                if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                then BitVec.ofNat w 1 else 0 else st.mem a } := by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ rem ih =>
      intro f hf _ rO mO hr0' hr1' hr7O hmO
      have hmO_unch : ∀ a, a < bitPos → mO a = st.mem a := fun a ha => by
        rw [hmO a, dif_neg (by omega)]
      let s0 : RAMState w := { st with pc := pc₀ + 4, regs := rO, mem := mO }
      have dHead := detExec_plainSeq [.add 6 7 1, .loadMem 2 6] hHeadAt
        (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl) s0 rfl hh
      let s1 := execPlain [.add 6 7 1, .loadMem 2 6] s0
      have hs1_r2 : s1.regs 2 = pkt ⟨f, by omega⟩ := by
        simp only [s1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, s0, hr7O, hr1',
          bv_ofNat_add, bv_toNat_ofNat_lt (show SBase + (23 + f) < 2 ^ w by omega),
          Function.update_self]
        rw [show SBase + (23 + f) = SBase + 23 + f by omega, hmO_unch _ (by omega)]
        exact hpkt ⟨f, by omega⟩
      have dW := detExec_loadTape (dst := 3) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
        hWAt s1 (by simp [s1, execPlain, stepPlain, s0]) (by simp [s1, execPlain, stepPlain, s0, hh])
        (by simp [s1, execPlain, stepPlain, s0, hr7O]) (by omega)
        (by change mO SBase = BitVec.ofNat w memBound; rw [hmO_unch _ (by omega)]; exact hmB) (by omega)
      let s2 : RAMState w :=
        { st with
          pc := pc₀ + 10
          regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (memBound + 7))) 3 (BitVec.ofNat w w)
          mem := mO }
      have hdW' : DetExec prog 4 s1 s2 := by
        have hmw_eq : s1.mem (memBound + 7) = BitVec.ofNat w w := by
          change mO (memBound + 7) = BitVec.ofNat w w; rw [hmO_unch _ (by omega)]; exact hmW
        rw [hmw_eq] at dW
        have hs2_eq :
            { s1 with
              pc := pc₀ + 6 + 4
              regs := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (memBound + 7))) 3 (BitVec.ofNat w w) } = s2 := by
          cases st; simp [s2, s1, execPlain, stepPlain, s0]
        rwa [hs2_eq] at dW
      have hfw_le : (f + 1) * w ≤ 9 * w := Nat.mul_le_mul_right w (by omega)
      have hfw_eq : (f + 1) * w = f * w + w := by ring
      obtain ⟨rIn, hrIn0, hrIn1, hrIn7, dIn⟩ := emitPkt_inner hw (pos := bitPos + f * w) (fld := 23 + f)
        (pkt ⟨f, by omega⟩) hAt hDisj1
        (by omega) (by omega) st hh s2.regs mO
        (by simp [s2, s1, execPlain, stepPlain, s0, hr0'])
        (by simp [s2, s1, execPlain, stepPlain, s0, hr1'])
        (by simp [s2, hs1_r2]) (by simp [s2])
        (by simp [s2, s1, execPlain, stepPlain, s0, hr7O])
        (by rw [hmO_unch _ (by omega)]; exact hmB)
        (by rw [hmO_unch _ (by omega)]; exact hmW1)
      let mNext : ℕ → BitVec w := fun a =>
        if bitPos + f * w ≤ a ∧ a < bitPos + f * w + w then
          if (pkt ⟨f, by omega⟩).getLsbD (a - (bitPos + f * w)) then BitVec.ofNat w 1 else 0
        else mO a
      have hmNext_eq : ∀ a, mNext a = if h : bitPos ≤ a ∧ a < bitPos + (f + 1) * w then
          let d := a - bitPos
          if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
          then BitVec.ofNat w 1 else 0 else st.mem a := fun a => by
        dsimp only [mNext]
        by_cases hcur : bitPos + f * w ≤ a ∧ a < bitPos + f * w + w
        · rw [if_pos hcur, dif_pos (by omega)]
          have hd_div : (a - bitPos) / w = f := by
            have h1 : a - bitPos = w * f + (a - (bitPos + f * w)) := by rw [mul_comm]; omega
            rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hd_mod : (a - bitPos) % w = a - (bitPos + f * w) := by
            have h1 : a - bitPos = w * f + (a - (bitPos + f * w)) := by rw [mul_comm]; omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [hd_div, hd_mod]
        · rw [if_neg hcur, hmO a]
          by_cases hprev : bitPos ≤ a ∧ a < bitPos + f * w
          · rw [dif_pos hprev, dif_pos (by omega)]
          · rw [dif_neg hprev, dif_neg (by omega)]
      let s3 : RAMState w := { st with pc := pc₀ + 23, regs := rIn, mem := mNext }
      have dTail := detExec_plainSeq [.loadImm 4 1, .add 1 1 4, .loadImm 5 32] hTailAt
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl) s3 rfl hh
      let s4 := execPlain [.loadImm 4 1, .add 1 1 4, .loadImm 5 32] s3
      have hpos_add : bitPos + f * w + w = bitPos + (f + 1) * w := by omega
      have hs4_props : s4.pc = pc₀ + 26 ∧ s4.halted = false ∧
          s4.regs 0 = BitVec.ofNat w (bitPos + (f + 1) * w) ∧
          s4.regs 1 = BitVec.ofNat w (23 + (f + 1)) ∧
          s4.regs 5 = BitVec.ofNat w 32 ∧ s4.regs 7 = BitVec.ofNat w SBase ∧ s4.mem = mNext := by
        refine ⟨by simp [s4, execPlain, stepPlain, s3],
          by simp [s4, execPlain, stepPlain, s3, hh],
          by simp [s4, execPlain, stepPlain, s3, hrIn0, hpos_add],
          by simp [s4, execPlain, stepPlain, s3, hrIn1, bv_ofNat_add, add_assoc],
          by simp [s4, execPlain, stepPlain, s3],
          by simp [s4, execPlain, stepPlain, s3, hrIn7],
          by simp [s4, execPlain, stepPlain, s3]⟩
      obtain ⟨h4pc, h4h, h4r0, h4r1, h4r5, h4r7, h4mem⟩ := hs4_props
      cases rem with
      | zero =>
        have hf8 : f + 1 = 9 := by omega
        have hge : ¬ (s4.regs 1).toNat < (s4.regs 5).toNat := by
          rw [h4r1, h4r5, hf8, bv_toNat_ofNat_lt (by omega)]; omega
        have dBr : DetExec prog 1 s4 { s4 with pc := pc₀ + 27 } := by
          have := detExec_branchLt_false h4h (by rw [h4pc]; exact hBr26) hge
          simpa [h4pc, add_assoc] using this
        have hs_eq : { s4 with pc := pc₀ + 27 } =
            { st with
              pc := pc₀ + 27
              regs := s4.regs
              mem := fun a => if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                let d := a - bitPos
                if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                then BitVec.ofNat w 1 else 0 else st.mem a } := by
          cases st; simp only [RAMState.mk.injEq, true_and]
          refine ⟨funext fun a => by simp only [h4mem, hmNext_eq a, hf8],
            by simp [s4, execPlain, stepPlain, s3],
            by simp [s4, execPlain, stepPlain, s3]⟩
        rw [hs_eq] at dBr
        refine ⟨s4.regs, by rw [h4r0, hf8], h4r7, ?_⟩
        have htot := (((dHead.trans hdW').trans dIn).trans dTail).trans dBr
        dsimp only [List.length_cons, List.length_nil] at htot
        rwa [show 0 + 1 + 1 + 4 + 13 * w + (0 + 1 + 1 + 1) + 1 = 1 * (13 * w + 10) by ring] at htot
      | succ rem' =>
        have hlt : (s4.regs 1).toNat < (s4.regs 5).toNat := by
          rw [h4r1, h4r5, bv_toNat_ofNat_lt (by omega), bv_toNat_ofNat_lt (by omega)]; omega
        have dBr : DetExec prog 1 s4 { st with pc := pc₀ + 4, regs := s4.regs, mem := mNext } := by
          have := detExec_branchLt_true h4h (by rw [h4pc]; exact hBr26) hlt
          have hs_eq : { s4 with pc := pc₀ + 4 } = { st with pc := pc₀ + 4, regs := s4.regs, mem := mNext } := by
            cases st; simp [s4, execPlain, stepPlain, s3]
          rwa [hs_eq] at this
        obtain ⟨regs', h0', h7', dRest⟩ := ih (f + 1) (by omega) (by omega) s4.regs mNext h4r0 h4r1 h4r7 hmNext_eq
        refine ⟨regs', h0', h7', ?_⟩
        have htot := ((((dHead.trans hdW').trans dIn).trans dTail).trans dBr).trans dRest
        dsimp only [List.length_cons, List.length_nil] at htot
        rwa [show 0 + 1 + 1 + 4 + 13 * w + (0 + 1 + 1 + 1) + 1 + (rem' + 1) * (13 * w + 10) = (rem' + 2) * (13 * w + 10) by ring] at htot
  exact hloop 9 0 (by omega) (by omega) regs0 st.mem (by simpa using hr0) (by simpa using hr1) hr7
    (fun a => by rw [dif_neg (by omega)])

private lemma detExec_emitPkt {w : ℕ} (hw : 4 ≤ w) {prog : RAMProgram}
    {pc₀ SBase memBound bitPos curPkts : ℕ}
    (hAt : progAt prog pc₀ (emitPkt pc₀))
    (hDisj1 : memBound + 19 ≤ SBase)
    (hDisj2 : SBase + 32 ≤ bitPos)
    (hBound : bitPos + 10 * w < 2 ^ w)
    (hCur : curPkts + 1 < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmW : st.mem (memBound + 7) = BitVec.ofNat w w)
    (hmW1 : st.mem (memBound + 18) = BitVec.ofNat w (w - 1))
    (hmBP : st.mem (SBase + 12) = BitVec.ofNat w bitPos)
    (hmCP : st.mem (SBase + 10) = BitVec.ofNat w curPkts)
    (pkt : Fin 10 → BitVec w)
    (hpkt : ∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) :
    ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog steps st
        { st with
          pc := pc₀ + 43
          regs := regs'
          mem := fun a =>
            if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
            else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
            else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
              let d := a - bitPos
              if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
              then BitVec.ofNat w 1 else 0
            else st.mem a } := by
  -- Step 1: Init (pc₀ .. pc₀ + 4)
  have h1 := detExec_loadVar (dst := 0) (idx := 12) (SBase := SBase) (by decide) (by decide)
    (by simpa using emitPkt_subAt hAt 0 (loadVar 0 12) (by simp [loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl))
    st hpc hh hr7 (by omega)
  rw [hmBP] at h1
  let regs0a := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 12))) 0 (BitVec.ofNat w bitPos)
  let regs0 := Function.update regs0a 1 (BitVec.ofNat w 23)
  have h2 : DetExec prog 1 { st with pc := pc₀ + 3, regs := regs0a } { st with pc := pc₀ + 4, regs := regs0 } := by
    have := detExec_plain_one (st := { st with pc := pc₀ + 3, regs := regs0a }) hh
      (progAt_getElem? hAt (by rw [emitPkt_length]; omega) (.loadImm 1 23) rfl) rfl
    simpa [stepPlain, regs0, add_assoc] using this
  have d0 : DetExec prog 4 st { st with pc := pc₀ + 4, regs := regs0 } := h1.trans h2
  -- Step 2: Outer loop (pc₀ + 4 .. pc₀ + 27)
  obtain ⟨regs1, hr1_0, hr1_7, d1⟩ := emitPkt_outer hw pkt hAt hDisj1 hDisj2 hBound st hh hmB hmW hmW1 hpkt regs0
    (by simp [regs0, regs0a]) (by simp [regs0]) (by simp [regs0, regs0a, hr7])
  -- Step 3: Epilogue (pc₀ + 27 .. pc₀ + 43) — 16 plain instructions executed cleanly via `loadTape`/`storeVar`/`loadVar`
  let mMid : ℕ → BitVec w := fun a =>
    if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
      let d := a - bitPos
      if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
      then BitVec.ofNat w 1 else 0
    else st.mem a
  have hmMid_unch : ∀ a, a < bitPos → mMid a = st.mem a := fun a ha => by dsimp only [mMid]; rw [dif_neg (by omega)]
  have dE1 := detExec_loadTape (dst := 4) (idx := 7) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
    (emitPkt_subAt hAt 27 (loadTape 4 7) (by simp [loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl))
    { st with pc := pc₀ + 27, regs := regs1, mem := mMid } rfl hh hr1_7 (by omega)
    (by change mMid SBase = BitVec.ofNat w memBound; rw [hmMid_unch _ (by omega)]; exact hmB) (by omega)
  rw [show ({ st with pc := pc₀ + 27, regs := regs1, mem := mMid } : RAMState w).mem (memBound + 7) = BitVec.ofNat w w by
    change mMid (memBound + 7) = BitVec.ofNat w w; rw [hmMid_unch _ (by omega)]; exact hmW] at dE1
  let rE1 := Function.update (Function.update regs1 6 (BitVec.ofNat w (memBound + 7))) 4 (BitVec.ofNat w w)
  have dE1' : DetExec prog 4 { st with pc := pc₀ + 27, regs := regs1, mem := mMid }
      { st with pc := pc₀ + 31, regs := rE1, mem := mMid } := by
    simpa [rE1, add_assoc] using dE1
  let rE2 := Function.update rE1 0 (BitVec.ofNat w (bitPos + 10 * w))
  have dE2 : DetExec prog 1 { st with pc := pc₀ + 31, regs := rE1, mem := mMid }
      { st with pc := pc₀ + 32, regs := rE2, mem := mMid } := by
    have hadd : rE1 0 + rE1 4 = BitVec.ofNat w (bitPos + 10 * w) := by
      simp [rE1, hr1_0, bv_ofNat_add, show bitPos + 9 * w + w = bitPos + 10 * w by ring]
    have := detExec_plain_one (st := { st with pc := pc₀ + 31, regs := rE1, mem := mMid }) hh
      (progAt_getElem? hAt (by rw [emitPkt_length]; omega) (.add 0 0 4) rfl) rfl
    simpa [stepPlain, hadd, rE2, add_assoc] using this
  have dE3 := detExec_storeVar (src := 0) (idx := 12) (SBase := SBase) (by decide)
    (emitPkt_subAt hAt 32 (storeVar 12 0) (by simp [storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl))
    { st with pc := pc₀ + 32, regs := rE2, mem := mMid } rfl hh (by simp [rE2, rE1, hr1_7]) (by omega)
  let rE3 := Function.update rE2 6 (BitVec.ofNat w (SBase + 12))
  let mE3 := Function.update mMid (SBase + 12) (BitVec.ofNat w (bitPos + 10 * w))
  have dE3' : DetExec prog 3 { st with pc := pc₀ + 32, regs := rE2, mem := mMid }
      { st with pc := pc₀ + 35, regs := rE3, mem := mE3 } := by
    simpa [rE3, mE3, rE2, add_assoc] using dE3
  have dE4 := detExec_loadVar (dst := 0) (idx := 10) (SBase := SBase) (by decide) (by decide)
    (emitPkt_subAt hAt 35 (loadVar 0 10) (by simp [loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl))
    { st with pc := pc₀ + 35, regs := rE3, mem := mE3 } rfl hh (by simp [rE3, rE2, rE1, hr1_7]) (by omega)
  have hmE3_10 : mE3 (SBase + 10) = BitVec.ofNat w curPkts := by
    simp only [mE3, Function.update_of_ne (show SBase + 10 ≠ SBase + 12 by omega)]
    rw [hmMid_unch _ (by omega)]; exact hmCP
  let rE4 := Function.update (Function.update rE3 6 (BitVec.ofNat w (SBase + 10))) 0 (BitVec.ofNat w curPkts)
  have dE4' : DetExec prog 3 { st with pc := pc₀ + 35, regs := rE3, mem := mE3 }
      { st with pc := pc₀ + 38, regs := rE4, mem := mE3 } := by
    simpa [rE4, hmE3_10, add_assoc] using dE4
  let rE5a := Function.update rE4 1 (BitVec.ofNat w 1)
  let rE5 := Function.update rE5a 0 (BitVec.ofNat w (curPkts + 1))
  have dE5a : DetExec prog 1 { st with pc := pc₀ + 38, regs := rE4, mem := mE3 }
      { st with pc := pc₀ + 39, regs := rE5a, mem := mE3 } := by
    have := detExec_plain_one (st := { st with pc := pc₀ + 38, regs := rE4, mem := mE3 }) hh
      (progAt_getElem? hAt (by rw [emitPkt_length]; omega) (.loadImm 1 1) rfl) rfl
    simpa [stepPlain, rE5a, add_assoc] using this
  have dE5b : DetExec prog 1 { st with pc := pc₀ + 39, regs := rE5a, mem := mE3 }
      { st with pc := pc₀ + 40, regs := rE5, mem := mE3 } := by
    have hadd : rE5a 0 + rE5a 1 = BitVec.ofNat w (curPkts + 1) := by simp [rE5a, rE4, bv_ofNat_add]
    have := detExec_plain_one (st := { st with pc := pc₀ + 39, regs := rE5a, mem := mE3 }) hh
      (progAt_getElem? hAt (by rw [emitPkt_length]; omega) (.add 0 0 1) rfl) rfl
    simpa [stepPlain, hadd, rE5, add_assoc] using this
  have dE6 := detExec_storeVar (src := 0) (idx := 10) (SBase := SBase) (by decide)
    (emitPkt_subAt hAt 40 (storeVar 10 0) (by simp [storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl))
    { st with pc := pc₀ + 40, regs := rE5, mem := mE3 } rfl hh (by simp [rE5, rE5a, rE4, rE3, rE2, rE1, hr1_7]) (by omega)
  let rFin := Function.update rE5 6 (BitVec.ofNat w (SBase + 10))
  have hmFin : Function.update mE3 (SBase + 10) (BitVec.ofNat w (curPkts + 1)) =
      fun a =>
        if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
        else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
        else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
          let d := a - bitPos
          if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
          then BitVec.ofNat w 1 else 0
        else st.mem a := by
    funext a
    by_cases h10 : a = SBase + 10
    · subst h10; rw [Function.update_self, if_neg (by omega), if_pos rfl]
    · rw [Function.update_of_ne h10]
      by_cases h12 : a = SBase + 12
      · subst h12; simp [mE3]
      · simp [mE3, h12, h10, mMid]
  have dE6' : DetExec prog 3 { st with pc := pc₀ + 40, regs := rE5, mem := mE3 }
      { st with
        pc := pc₀ + 43
        regs := rFin
        mem := fun a =>
          if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
          else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
          else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
            let d := a - bitPos
            if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
            then BitVec.ofNat w 1 else 0
          else st.mem a } := by
    have hr5_0 : rE5 0 = BitVec.ofNat w (curPkts + 1) := by simp [rE5]
    simpa [rFin, hr5_0, hmFin, add_assoc] using dE6
  refine ⟨4 + 9 * (13 * w + 10) + 4 + 1 + 3 + 3 + 1 + 1 + 3, rFin, by omega,
    by simp [rFin, rE5, rE5a, rE4, rE3, rE2, rE1, hr1_7],
    (((((((d0.trans d1).trans dE1').trans dE2).trans dE3').trans dE4').trans dE5a).trans dE5b).trans dE6'⟩

/-! ## Section 5a: Phase 1 (Backup & Host Init) and Phase 6 (Final Coin Flip) -/

/-- Phase 1 (PC `0 .. 53`, length `54`):
1. Compute `anchor = 2^(w - 1)` and store `mem[anchor] := D[1] = memBound`;
2. Backward-copy `D[0 .. R_D - 1]` to `mem[memBound .. memBound + R_D - 1]`;
3. Backward-copy `D_host` (`mem[memBound + 20 .. memBound + 20 + hostLen - 1]`) to `mem[0 .. hostLen - 1]`;
4. Zero all 8 registers so `relocH3` starts in an exact `RAMState.init w D_in` configuration. -/
private def phase1Prog : RAMProgram :=
  findAnchor 0 ++                         -- 0..7
  [ .loadImm 4 1,                         -- 8
    .loadMem 5 4,                         -- 9:  r5 := D[1] = memBound
    .storeMem 0 5,                        -- 10: mem[anchor] := memBound
    .loadImm 3 0,                         -- 11: r3 := 0
    .add 6 5 3,                           -- 12: r6 := memBound (preserved by copyBackLoop)
    .loadMem 2 3,                         -- 13: r2 := D[0] = R_D
    .add 0 2 3,                           -- 14: r0 := R_D (srcEnd)
    .add 1 5 2 ] ++                       -- 15: r1 := memBound + R_D (dstEnd)
  copyBackLoop 16 ++                      -- 16..25
  [ .loadImm 3 2,                         -- 26
    .add 3 6 3,                           -- 27: memBound + 2
    .loadMem 0 3,                         -- 28: r0 := D[2] = 20
    .add 0 6 0,                           -- 29: r0 := memBound + 20
    .loadImm 3 3,                         -- 30
    .add 3 6 3,                           -- 31: memBound + 3
    .loadMem 2 3,                         -- 32: r2 := D[3] = hostLen
    .add 0 0 2,                           -- 33: r0 := memBound + 20 + hostLen (srcEnd)
    .loadImm 3 0,                         -- 34
    .add 1 2 3 ] ++                       -- 35: r1 := hostLen (dstEnd)
  copyBackLoop 36 ++                      -- 36..45
  [ .loadImm 0 0, .loadImm 1 0, .loadImm 2 0, .loadImm 3 0,
    .loadImm 4 0, .loadImm 5 0, .loadImm 6 0, .loadImm 7 0 ] -- 46..53

private lemma phase1Prog_length : phase1Prog.length = 54 := rfl

private lemma phase1_spec {w : ℕ} (hw : 4 ≤ w) {prog : RAMProgram}
    (hAt : progAt prog 0 phase1Prog)
    (D : ℕ → BitVec w) (R_D memBound hostLen : ℕ)
    (hD0 : D 0 = BitVec.ofNat w R_D)
    (hD1 : D 1 = BitVec.ofNat w memBound)
    (hD2 : D 2 = BitVec.ofNat w 20)
    (hD3 : D 3 = BitVec.ofNat w hostLen)
    (hHostLe : hostLen < memBound)
    (hHostR : 20 + hostLen ≤ R_D)
    (hBound : memBound + R_D < 2 ^ (w - 1)) :
    let anchor := 2 ^ (w - 1)
    let D_in : ℕ → BitVec w := fun a =>
      if a < hostLen then D (20 + a)
      else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
      else if a = anchor then BitVec.ofNat w memBound
      else D a
    DetExec prog (4 * w + 7 * R_D + 7 * hostLen + 36) (RAMState.init w D)
      { pc := 54, regs := fun _ => 0, mem := D_in, halted := false, accepted := false } := by
  have h2w : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hSub : ∀ (off : ℕ) (sub : RAMProgram) (hle : off + sub.length ≤ 54),
      (∀ i (hi : i < sub.length), phase1Prog[off + i]'(by rw [phase1Prog_length]; omega) = sub[i]) →
      progAt prog off sub := fun off sub hle hsub i hi => by
    have := hAt (off + i) (by rw [phase1Prog_length]; omega)
    rw [zero_add] at this; rw [this, hsub i hi]
  -- 1. findAnchor 0 (0..7)
  obtain ⟨rA, _, hrA0, dA⟩ := detExec_findAnchor (by omega)
    (hSub 0 (findAnchor 0) (by simp [findAnchor]) (fun i hi => by simp [findAnchor] at hi; interval_cases i <;> rfl))
    (RAMState.init w D) rfl rfl
  -- 2. Straight-line 8..15
  let seq1 : RAMProgram :=
    [.loadImm 4 1, .loadMem 5 4, .storeMem 0 5, .loadImm 3 0,
     .add 6 5 3, .loadMem 2 3, .add 0 2 3, .add 1 5 2]
  have dS1 := detExec_plainSeq seq1
    (hSub 8 seq1 (by simp [seq1]) (fun i hi => by simp [seq1] at hi; interval_cases i <;> rfl))
    (by intro i hi; simp [seq1] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    { RAMState.init w D with pc := 8, regs := rA } rfl rfl
  let s1 := execPlain seq1 { RAMState.init w D with pc := 8, regs := rA }
  let m1 : ℕ → BitVec w := Function.update D (2 ^ (w - 1)) (BitVec.ofNat w memBound)
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have hs1_mem : s1.mem = m1 := by
    simp only [s1, seq1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, RAMState.init,
      hrA0, h1nat, hD1, bv_toNat_ofNat_lt h2w, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 8) ≠ 4),
      Function.update_of_ne (by decide : (0 : Fin 8) ≠ 5)]
    rfl
  have hm1_0 : m1 0 = BitVec.ofNat w R_D := by
    dsimp only [m1]; rw [Function.update_of_ne (ne_of_lt (Nat.pow_pos (by norm_num))), hD0]
  have hs1_props : s1.pc = 16 ∧ s1.halted = false ∧
      s1.regs 0 = BitVec.ofNat w R_D ∧ s1.regs 1 = BitVec.ofNat w (memBound + R_D) ∧
      s1.regs 2 = BitVec.ofNat w R_D ∧ s1.regs 6 = BitVec.ofNat w memBound := by
    refine ⟨by simp [s1, seq1, execPlain, stepPlain], by simp [s1, seq1, execPlain, stepPlain, RAMState.init],
      ?_, ?_, ?_, ?_⟩
    · simp only [s1, seq1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, RAMState.init,
        hrA0, h1nat, h0nat, hD1, bv_toNat_ofNat_lt h2w, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 4),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 5),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1)]
      change m1 0 + BitVec.ofNat w 0 = BitVec.ofNat w R_D; rw [hm1_0]; simp
    · simp only [s1, seq1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, RAMState.init,
        hrA0, h1nat, h0nat, hD1, bv_toNat_ofNat_lt h2w, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 4),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 5),
        Function.update_of_ne (by decide : (5 : Fin 8) ≠ 3),
        Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (5 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (5 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0)]
      change BitVec.ofNat w memBound + m1 0 = BitVec.ofNat w (memBound + R_D); rw [hm1_0, bv_ofNat_add]
    · simp only [s1, seq1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, RAMState.init,
        hrA0, h1nat, h0nat, hD1, bv_toNat_ofNat_lt h2w, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 4),
        Function.update_of_ne (by decide : (0 : Fin 8) ≠ 5),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 6),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 1)]
      exact hm1_0
    · simp only [s1, seq1, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, RAMState.init,
        h1nat, hD1, Function.update_self,
        Function.update_of_ne (by decide : (5 : Fin 8) ≠ 3),
        Function.update_of_ne (by decide : (6 : Fin 8) ≠ 2),
        Function.update_of_ne (by decide : (6 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (6 : Fin 8) ≠ 1)]
      simp
  obtain ⟨hs1_pc, hs1_h, hs1_0, hs1_1, hs1_2, hs1_6⟩ := hs1_props
  -- 3. copyBackLoop 16: D[0..R_D-1] → mem[memBound..memBound+R_D-1]
  obtain ⟨rC1, hrC1_6, _, dC1⟩ := detExec_copyBackLoop (by omega)
    (src := 0) (dst := memBound) (n := R_D)
    (hSub 16 (copyBackLoop 16) (by simp [copyBackLoop]) (fun i hi => by simp [copyBackLoop] at hi; interval_cases i <;> rfl))
    (Or.inl (Nat.zero_le _)) (by omega) (by omega) s1 hs1_pc hs1_h (by simpa using hs1_0) hs1_1 hs1_2
  let m2 : ℕ → BitVec w := fun a =>
    if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
    else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound else D a
  have hm2_eq : (fun a => if memBound ≤ a ∧ a < memBound + R_D then s1.mem (0 + (a - memBound)) else s1.mem a) = m2 := by
    funext a; rw [hs1_mem]; dsimp only [m1, m2]
    by_cases h : memBound ≤ a ∧ a < memBound + R_D
    · rw [if_pos h, if_pos h, zero_add, Function.update_of_ne (by omega)]
    · rw [if_neg h, if_neg h]
      by_cases ha : a = 2 ^ (w - 1)
      · subst ha; simp
      · simp [ha]
  rw [hm2_eq] at dC1
  have hrC1_6' : rC1 6 = BitVec.ofNat w memBound := hrC1_6.trans hs1_6
  -- 4. Straight-line 26..35
  let sC1 : RAMState w := { s1 with pc := 26, regs := rC1, mem := m2 }
  let seq2 : RAMProgram :=
    [.loadImm 3 2, .add 3 6 3, .loadMem 0 3, .add 0 6 0,
     .loadImm 3 3, .add 3 6 3, .loadMem 2 3, .add 0 0 2, .loadImm 3 0, .add 1 2 3]
  have dS2 := detExec_plainSeq seq2
    (hSub 26 seq2 (by simp [seq2]) (fun i hi => by simp [seq2] at hi; interval_cases i <;> rfl))
    (by intro i hi; simp [seq2] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    sC1 rfl hs1_h
  let s2 := execPlain seq2 sC1
  have hm2_2 : m2 (memBound + 2) = BitVec.ofNat w 20 := by
    dsimp only [m2]; rw [if_pos (by omega), show memBound + 2 - memBound = 2 by omega, hD2]
  have hm2_3 : m2 (memBound + 3) = BitVec.ofNat w hostLen := by
    dsimp only [m2]; rw [if_pos (by omega), show memBound + 3 - memBound = 3 by omega, hD3]
  have hs2_props : s2.pc = 36 ∧ s2.halted = false ∧ s2.mem = m2 ∧
      s2.regs 0 = BitVec.ofNat w (memBound + 20 + hostLen) ∧
      s2.regs 1 = BitVec.ofNat w (0 + hostLen) ∧
      s2.regs 2 = BitVec.ofNat w hostLen := by
    refine ⟨by simp [s2, seq2, execPlain, stepPlain, sC1],
      by simp [s2, seq2, execPlain, stepPlain, sC1, hs1_h],
      by simp [s2, seq2, execPlain, stepPlain, sC1], ?_, ?_, ?_⟩
    · simp [s2, seq2, execPlain, stepPlain, sC1, hrC1_6', bv_ofNat_add,
        bv_toNat_ofNat_lt (show memBound + 2 < 2 ^ w by omega),
        bv_toNat_ofNat_lt (show memBound + 3 < 2 ^ w by omega), hm2_2, hm2_3]
    · simp [s2, seq2, execPlain, stepPlain, sC1, hrC1_6', bv_ofNat_add,
        bv_toNat_ofNat_lt (show memBound + 3 < 2 ^ w by omega), hm2_3]
    · simp [s2, seq2, execPlain, stepPlain, sC1, hrC1_6', bv_ofNat_add,
        bv_toNat_ofNat_lt (show memBound + 3 < 2 ^ w by omega), hm2_3]
  obtain ⟨hs2_pc, hs2_h, hs2_m, hs2_0, hs2_1, hs2_2⟩ := hs2_props
  -- 5. copyBackLoop 36: mem[memBound+20..memBound+20+hostLen-1] → mem[0..hostLen-1]
  obtain ⟨rC2, _, _, dC2⟩ := detExec_copyBackLoop (by omega)
    (src := memBound + 20) (dst := 0) (n := hostLen)
    (hSub 36 (copyBackLoop 36) (by simp [copyBackLoop]) (fun i hi => by simp [copyBackLoop] at hi; interval_cases i <;> rfl))
    (Or.inr (by omega)) (by omega) (by omega) s2 hs2_pc hs2_h hs2_0 hs2_1 hs2_2
  let D_in : ℕ → BitVec w := fun a =>
    if a < hostLen then D (20 + a)
    else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
    else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
    else D a
  have hm3_eq : (fun a => if 0 ≤ a ∧ a < 0 + hostLen then s2.mem (memBound + 20 + (a - 0)) else s2.mem a) = D_in := by
    funext a; rw [hs2_m]; dsimp only [m2, D_in]
    by_cases h : a < hostLen
    · rw [if_pos (by omega), if_pos h, if_pos (by omega), show memBound + 20 + (a - 0) - memBound = 20 + a by omega]
    · rw [if_neg (by omega), if_neg h]
  rw [hm3_eq] at dC2
  -- 6. Zero all 8 registers (46..53)
  let seqZ : RAMProgram :=
    [.loadImm 0 0, .loadImm 1 0, .loadImm 2 0, .loadImm 3 0,
     .loadImm 4 0, .loadImm 5 0, .loadImm 6 0, .loadImm 7 0]
  have dZ := detExec_plainSeq seqZ
    (hSub 46 seqZ (by simp [seqZ]) (fun i hi => by simp [seqZ] at hi; interval_cases i <;> rfl))
    (by intro i hi; simp [seqZ] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    { s2 with pc := 46, regs := rC2, mem := D_in } rfl hs2_h
  have hZeq : execPlain seqZ { s2 with pc := 46, regs := rC2, mem := D_in } =
      { pc := 54, regs := fun _ => 0, mem := D_in, halted := false, accepted := false } := by
    have hregsZ : (execPlain seqZ { s2 with pc := 46, regs := rC2, mem := D_in }).regs = fun _ => 0 := by
      funext r; fin_cases r <;> simp [seqZ, execPlain, stepPlain]
    have hacc2 : s2.accepted = false := by
      simp [s2, seq2, sC1, s1, seq1, execPlain, stepPlain, RAMState.init]
    cases hst : execPlain seqZ { s2 with pc := 46, regs := rC2, mem := D_in }
    simp only [RAMState.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg RAMState.pc hst; simpa [seqZ, execPlain, stepPlain] using this.symm
    · rw [← hregsZ, hst]
    · have := congrArg RAMState.mem hst; simpa [seqZ, execPlain, stepPlain] using this.symm
    · have := congrArg RAMState.halted hst; simpa [seqZ, execPlain, stepPlain, hs2_h] using this.symm
    · have := congrArg RAMState.accepted hst; simpa [seqZ, execPlain, stepPlain, hacc2] using this.symm
  rw [hZeq] at dZ
  have htot := ((((dA.trans (by simpa using dS1)).trans dC1).trans (by simpa [sC1] using dS2)).trans dC2).trans dZ
  dsimp only [seq1, seq2, seqZ, List.length_cons, List.length_nil] at htot
  rwa [show 4 * w + 2 + 8 + (7 * R_D + 4) + 10 + (7 * hostLen + 4) + 8 =
    4 * w + 7 * R_D + 7 * hostLen + 36 by omega] at htot

/-- Phase 6 (length `20`): guess `k_p = Nat.clog 2 p` bits forming `r < 2^k_p`, accept iff `r < acc`. -/
private def phase6Prog (pc₀ : ℕ) : RAMProgram :=
  loadVar 0 8 ++                    -- +0..2:  r0 := acc
  loadTape 1 12 ++                  -- +3..6:  r1 := k_p
  [ .loadImm 2 0,                   -- +7:     r2 := 0 (random r)
    .loadImm 3 0,                   -- +8:     r3 := 0
    .loadImm 5 1,                   -- +9:     r5 := 1
    .branchLt 3 1 (pc₀ + 12),       -- +10:    if 0 < rem goto body
    .branchLt 3 5 (pc₀ + 17),       -- +11:    0 < 1 -> compare
    .guessBit 4,                    -- +12:    bit
    .shl 2 2 5,                     -- +13:    r2 := r2 <<< 1
    .add 2 2 4,                     -- +14:    r2 += bit
    .sub 1 1 5,                     -- +15:    rem -= 1
    .branchLt 3 5 (pc₀ + 10),       -- +16:    loop
    .branchLt 2 0 (pc₀ + 19),       -- +17:    if r < acc goto accept
    .haltReject,                    -- +18
    .haltAccept ]                   -- +19

private lemma phase6Prog_length (pc₀ : ℕ) : (phase6Prog pc₀).length = 20 := rfl

private lemma phase6_spec (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pc₀ SBase memBound acc : ℕ}
    (hAt : progAt prog pc₀ (phase6Prog pc₀))
    (hp2 : 2 * p < 2 ^ w) (hacc : acc < p)
    (hSBase : SBase + 32 < 2 ^ w) (hmBound : memBound + 19 < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmAcc : st.mem (SBase + 8) = BitVec.ofNat w acc)
    (hmKp : st.mem (memBound + 12) = BitVec.ofNat w (Nat.clog 2 p))
    (fuel : ℕ) (hfuel : 6 * Nat.clog 2 p + 15 ≤ fuel) :
    haltsWithin prog fuel st ∧ evalCount p prog fuel st = (acc : ZMod p) := by
  let kp := Nat.clog 2 p
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp_le : p ≤ 2 ^ kp := Nat.le_pow_clog (by norm_num) p
  have h2kp_lt : 2 ^ kp < 2 ^ w := by
    have h1 : 2 ^ kp < 2 * p := by
      cases hkp : kp with
      | zero => simp; omega
      | succ m =>
        have hlt : 2 ^ m < p := by
          by_contra hle
          push_neg at hle
          have hclog : Nat.clog 2 p ≤ m := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
          dsimp only [kp] at hkp; omega
        rw [pow_succ']; omega
    omega
  have hkp_lt : kp < 2 ^ w := lt_trans Nat.lt_two_pow_self h2kp_lt
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have hSub : ∀ (off : ℕ) (sub : RAMProgram) (hle : off + sub.length ≤ 20),
      (∀ i (hi : i < sub.length), (phase6Prog pc₀)[off + i]'(by rw [phase6Prog_length]; omega) = sub[i]) →
      progAt prog (pc₀ + off) sub := fun off sub hle hsub i hi => by
    have := hAt (off + i) (by rw [phase6Prog_length]; omega)
    rw [← add_assoc] at this; rw [this, hsub i hi]
  -- Prefix (pc₀ .. pc₀ + 10)
  have d1 := detExec_loadVar (dst := 0) (idx := 8) (SBase := SBase) (by decide) (by decide)
    (by simpa using hSub 0 (loadVar 0 8) (by simp [loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl))
    st hpc hh hr7 (by omega)
  rw [hmAcc] at d1
  let r1 := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 8))) 0 (BitVec.ofNat w acc)
  have d2 := detExec_loadTape (dst := 1) (idx := 12) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
    (hSub 3 (loadTape 1 12) (by simp [loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl))
    { st with pc := pc₀ + 3, regs := r1 } rfl hh (by simp [r1, hr7]) (by omega) hmB (by omega)
  rw [show ({ st with pc := pc₀ + 3, regs := r1 } : RAMState w).mem (memBound + 12) = BitVec.ofNat w kp from hmKp] at d2
  let r2 := Function.update (Function.update r1 6 (BitVec.ofNat w (memBound + 12))) 1 (BitVec.ofNat w kp)
  have d3 := detExec_plainSeq [.loadImm 2 0, .loadImm 3 0, .loadImm 5 1]
    (hSub 7 [.loadImm 2 0, .loadImm 3 0, .loadImm 5 1] (by simp) (fun i hi => by simp at hi; interval_cases i <;> rfl))
    (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl)
    { st with pc := pc₀ + 7, regs := r2 } rfl hh
  let sInit := execPlain [.loadImm 2 0, .loadImm 3 0, .loadImm 5 1] { st with pc := pc₀ + 7, regs := r2 }
  have dPre : DetExec prog 10 st sInit :=
    (d1.trans (by simpa [r1, add_assoc] using d2)).trans (by simpa [r2, add_assoc] using d3)
  -- Instructions at +10 .. +19
  have hg10 : prog[pc₀ + 10]? = some (.branchLt 3 1 (pc₀ + 12)) := progAt_getElem? hAt (by rw [phase6Prog_length]; omega) _ rfl
  have hg11 : prog[pc₀ + 11]? = some (.branchLt 3 5 (pc₀ + 17)) := progAt_getElem? hAt (by rw [phase6Prog_length]; omega) _ rfl
  have hg12 : prog[pc₀ + 12]? = some (.guessBit 4) := progAt_getElem? hAt (by rw [phase6Prog_length]; omega) _ rfl
  have hg16 : prog[pc₀ + 16]? = some (.branchLt 3 5 (pc₀ + 10)) := progAt_getElem? hAt (by rw [phase6Prog_length]; omega) _ rfl
  have hg17 : prog[pc₀ + 17]? = some (.branchLt 2 0 (pc₀ + 19)) := progAt_getElem? hAt (by rw [phase6Prog_length]; omega) _ rfl
  have hg18 : prog[pc₀ + 18]? = some .haltReject := progAt_getElem? hAt (by rw [phase6Prog_length]; omega) _ rfl
  have hg19 : prog[pc₀ + 19]? = some .haltAccept := progAt_getElem? hAt (by rw [phase6Prog_length]; omega) _ rfl
  have hBodyAt : progAt prog (pc₀ + 13) [.shl 2 2 5, .add 2 2 4, .sub 1 1 5] :=
    hSub 13 [.shl 2 2 5, .add 2 2 4, .sub 1 1 5] (by simp) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  -- Loop induction on `rem` bits remaining
  have hloop : ∀ (rem : ℕ) (rVal : ℕ), rem ≤ kp → (rVal + 1) * 2 ^ rem ≤ 2 ^ kp →
      ∀ (regs : Fin 8 → BitVec w),
        regs 0 = BitVec.ofNat w acc → regs 1 = BitVec.ofNat w rem →
        regs 2 = BitVec.ofNat w rVal → regs 3 = BitVec.ofNat w 0 → regs 5 = BitVec.ofNat w 1 →
        ∀ f, 6 * rem + 5 ≤ f →
          let stL : RAMState w := { st with pc := pc₀ + 10, regs := regs }
          haltsWithin prog f stL ∧
          evalCount p prog f stL =
            ∑ x : Fin (2 ^ rem), if rVal * 2 ^ rem + x.1 < acc then (1 : ZMod p) else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro rVal _ hrv regs hr0 hr1 hr2 hr3 hr5 f hf
      dsimp only
      let s0 : RAMState w := { st with pc := pc₀ + 10, regs := regs }
      have dA : DetExec prog 1 s0 { s0 with pc := pc₀ + 11 } := by
        have hge : ¬ (s0.regs 3).toNat < (s0.regs 1).toNat := by simp [s0, hr3, hr1, h0nat]
        simpa [s0, add_assoc] using detExec_branchLt_false (st := s0) hh (by simpa [s0] using hg10) hge
      have dB : DetExec prog 1 { s0 with pc := pc₀ + 11 } { s0 with pc := pc₀ + 17 } := by
        have hlt : (s0.regs 3).toNat < (s0.regs 5).toNat := by simp [s0, hr3, hr5, h0nat, h1nat]
        exact detExec_branchLt_true (st := { s0 with pc := pc₀ + 11 }) hh (by simpa [s0] using hg11) hlt
      have hrv_lt : rVal < 2 ^ w := by simp at hrv; omega
      by_cases hlt : rVal < acc
      · have hbr : (s0.regs 2).toNat < (s0.regs 0).toNat := by
          simp [s0, hr2, hr0, bv_toNat_ofNat_lt hrv_lt, bv_toNat_ofNat_lt (show acc < 2 ^ w by omega), hlt]
        have dC : DetExec prog 1 { s0 with pc := pc₀ + 17 } { s0 with pc := pc₀ + 19 } :=
          detExec_branchLt_true (st := { s0 with pc := pc₀ + 17 }) hh (by simpa [s0] using hg17) hbr
        have dD : DetExec prog 1 { s0 with pc := pc₀ + 19 } { s0 with pc := pc₀ + 19, halted := true, accepted := true } := by
          have := DetExec.single (prog := prog) (st := { s0 with pc := pc₀ + 19 }) hh (fun d h => by rw [show ({ s0 with pc := pc₀ + 19 } : RAMState w).pc = pc₀ + 19 from rfl, hg19] at h; cases h)
          simpa [s0, ramStep, hh, hg19] using this
        have htot := ((dA.trans dB).trans dC).trans dD
        refine ⟨htot.haltsWithin (by omega) (haltsWithin_halted prog _ rfl _), ?_⟩
        rw [htot.evalCount_eq p (by omega), evalCount_halted _ _ _ rfl]
        simp [hlt]
      · have hbr : ¬ (s0.regs 2).toNat < (s0.regs 0).toNat := by
          simp [s0, hr2, hr0, bv_toNat_ofNat_lt hrv_lt, bv_toNat_ofNat_lt (show acc < 2 ^ w by omega), hlt]
        have dC : DetExec prog 1 { s0 with pc := pc₀ + 17 } { s0 with pc := pc₀ + 18 } := by
          simpa [add_assoc] using detExec_branchLt_false (st := { s0 with pc := pc₀ + 17 }) hh (by simpa [s0] using hg17) hbr
        have dD : DetExec prog 1 { s0 with pc := pc₀ + 18 } { s0 with pc := pc₀ + 18, halted := true, accepted := false } := by
          have := DetExec.single (prog := prog) (st := { s0 with pc := pc₀ + 18 }) hh (fun d h => by rw [show ({ s0 with pc := pc₀ + 18 } : RAMState w).pc = pc₀ + 18 from rfl, hg18] at h; cases h)
          simpa [s0, ramStep, hh, hg18] using this
        have htot := ((dA.trans dB).trans dC).trans dD
        refine ⟨htot.haltsWithin (by omega) (haltsWithin_halted prog _ rfl _), ?_⟩
        rw [htot.evalCount_eq p (by omega), evalCount_halted _ _ _ rfl]
        simp [hlt]
    | succ rem ih =>
      intro rVal hrem hrv regs hr0 hr1 hr2 hr3 hr5 f hf
      dsimp only
      let s0 : RAMState w := { st with pc := pc₀ + 10, regs := regs }
      have dA : DetExec prog 1 s0 { s0 with pc := pc₀ + 12 } := by
        have hlt : (s0.regs 3).toNat < (s0.regs 1).toNat := by
          rw [show s0.regs 3 = BitVec.ofNat w 0 from hr3, show s0.regs 1 = BitVec.ofNat w (rem + 1) from hr1,
              h0nat, bv_toNat_ofNat_lt (by omega)]; omega
        exact detExec_branchLt_true (st := s0) hh (by simpa [s0] using hg10) hlt
      -- Helper for each guessed bit `bit ∈ {0, 1}`
      have hbranch : ∀ (bit : ℕ), bit ≤ 1 →
          let sG : RAMState w := { st with pc := pc₀ + 13, regs := Function.update regs 4 (BitVec.ofNat w bit) }
          haltsWithin prog (f - 2) sG ∧
          evalCount p prog (f - 2) sG =
            ∑ x : Fin (2 ^ rem), if (2 * rVal + bit) * 2 ^ rem + x.1 < acc then (1 : ZMod p) else 0 := by
        intro bit hbit
        dsimp only
        let sG : RAMState w := { st with pc := pc₀ + 13, regs := Function.update regs 4 (BitVec.ofNat w bit) }
        have dB := detExec_plainSeq [.shl 2 2 5, .add 2 2 4, .sub 1 1 5] hBodyAt
          (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl) sG rfl hh
        let sB := execPlain [.shl 2 2 5, .add 2 2 4, .sub 1 1 5] sG
        have hrv2 : (2 * rVal + 2) * 2 ^ rem ≤ 2 ^ kp := by
          calc (2 * rVal + 2) * 2 ^ rem = (rVal + 1) * (2 * 2 ^ rem) := by ring
            _ = (rVal + 1) * 2 ^ (rem + 1) := by rw [pow_succ']
            _ ≤ 2 ^ kp := hrv
        have hrv_lt : 2 * rVal + bit < 2 ^ w := by
          have h1 : 1 ≤ 2 ^ rem := Nat.one_le_two_pow
          have h2 : (2 * rVal + bit) * 1 ≤ (2 * rVal + 2) * 2 ^ rem := Nat.mul_le_mul (by omega) h1
          omega
        have hshl : BitVec.ofNat w rVal <<< (BitVec.ofNat w 1).toNat = BitVec.ofNat w (2 * rVal) := by
          rw [h1nat]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, bv_toNat_ofNat_lt (by omega), bv_toNat_ofNat_lt (by omega),
              Nat.shiftLeft_eq, pow_one, mul_comm, Nat.mod_eq_of_lt (by omega)]
        have hsub1 : BitVec.ofNat w (rem + 1) - BitVec.ofNat w 1 = BitVec.ofNat w rem := by
          simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := rem + 1) (b := 1) (by omega) (by omega)
        have hsB_props : sB.pc = pc₀ + 16 ∧ sB.halted = false ∧
            sB.regs 0 = BitVec.ofNat w acc ∧ sB.regs 1 = BitVec.ofNat w rem ∧
            sB.regs 2 = BitVec.ofNat w (2 * rVal + bit) ∧ sB.regs 3 = BitVec.ofNat w 0 ∧
            sB.regs 5 = BitVec.ofNat w 1 := by
          refine ⟨by simp [sB, execPlain, stepPlain, sG], by simp [sB, execPlain, stepPlain, sG, hh],
            by simp [sB, execPlain, stepPlain, sG, hr0],
            by simp [sB, execPlain, stepPlain, sG, hr1, hr5, hsub1],
            by
              simp only [sB, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, sG, hr2, hr5,
                Function.update_self, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 1),
                Function.update_of_ne (by decide : (2 : Fin 8) ≠ 4),
                Function.update_of_ne (by decide : (4 : Fin 8) ≠ 2),
                Function.update_of_ne (by decide : (1 : Fin 8) ≠ 4),
                Function.update_of_ne (by decide : (5 : Fin 8) ≠ 4),
                Function.update_of_ne (by decide : (5 : Fin 8) ≠ 2)]
              rw [hshl, bv_ofNat_add],
            by simp [sB, execPlain, stepPlain, sG, hr3],
            by simp [sB, execPlain, stepPlain, sG, hr5]⟩
        obtain ⟨hBpc, hBh, hB0, hB1, hB2, hB3, hB5⟩ := hsB_props
        have dBack : DetExec prog 1 sB { st with pc := pc₀ + 10, regs := sB.regs } := by
          have hlt : (sB.regs 3).toNat < (sB.regs 5).toNat := by simp [hB3, hB5, h0nat, h1nat]
          have := detExec_branchLt_true hBh (by rw [hBpc]; exact hg16) hlt
          have hseq : { sB with pc := pc₀ + 10 } = { st with pc := pc₀ + 10, regs := sB.regs } := by
            cases st; simp [sB, execPlain, stepPlain, sG]
          rwa [hseq] at this
        have hdet4 : DetExec prog 4 sG { st with pc := pc₀ + 10, regs := sB.regs } := dB.trans dBack
        obtain ⟨hh_ih, hev_ih⟩ := ih (2 * rVal + bit) (by omega) (by
          calc (2 * rVal + bit + 1) * 2 ^ rem ≤ (2 * rVal + 2) * 2 ^ rem := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 2 ^ kp := hrv2) sB.regs hB0 hB1 hB2 hB3 hB5 (f - 2 - 4) (by omega)
        refine ⟨hdet4.haltsWithin (by omega) hh_ih, ?_⟩
        rw [hdet4.evalCount_eq p (by omega), hev_ih]
      have hG0 := hbranch 0 (by omega)
      have hG1 := hbranch 1 (by omega)
      have hhGuess : haltsWithin prog (f - 1) { s0 with pc := pc₀ + 12 } :=
        haltsWithin_guessStep hh (by simpa [s0] using hg12) (by omega)
          (by simpa [s0, Nat.sub_sub, add_assoc] using hG0.1)
          (by simpa [s0, Nat.sub_sub, add_assoc] using hG1.1)
      refine ⟨dA.haltsWithin (by omega) hhGuess, ?_⟩
      rw [dA.evalCount_eq p (by omega),
          evalCount_guessStep p (st := { s0 with pc := pc₀ + 12 }) hh (by simpa [s0] using hg12) (by omega)]
      simp only [s0, Nat.sub_sub, show 1 + 1 = 2 by rfl, show pc₀ + 12 + 1 = pc₀ + 13 by omega]
      rw [show (0 : BitVec w) = BitVec.ofNat w 0 from rfl, hG0.2, hG1.2]
      -- Split `∑ x : Fin (2^(rem + 1))` into low half `[0, 2^rem)` and high half `[2^rem, 2^(rem+1))`
      let eSplit : Fin (2 ^ (rem + 1)) ≃ Fin (2 ^ rem) ⊕ Fin (2 ^ rem) :=
        { toFun := fun x =>
            if h : x.1 < 2 ^ rem then Sum.inl ⟨x.1, h⟩
            else Sum.inr ⟨x.1 - 2 ^ rem, by rw [pow_succ] at x; omega⟩
          invFun := fun s => match s with
            | Sum.inl y => ⟨y.1, by rw [pow_succ]; omega⟩
            | Sum.inr y => ⟨2 ^ rem + y.1, by rw [pow_succ]; omega⟩
          left_inv := fun x => by
            dsimp only; split_ifs with h
            · rfl
            · ext; dsimp only; omega
          right_inv := fun s => by
            cases s with
            | inl y => simp [y.2]
            | inr y =>
              dsimp only; rw [dif_neg (by omega)]; congr 1; ext; dsimp only; omega }
      symm
      rw [Fintype.sum_equiv eSplit _ (fun s => match s with
            | Sum.inl y => if (2 * rVal + 0) * 2 ^ rem + y.1 < acc then (1 : ZMod p) else 0
            | Sum.inr y => if (2 * rVal + 1) * 2 ^ rem + y.1 < acc then (1 : ZMod p) else 0) (fun x => by
        dsimp only [eSplit, Equiv.coe_fn_mk]
        by_cases h : x.1 < 2 ^ rem
        · rw [dif_pos h]; dsimp only
          have hpow : rVal * 2 ^ (rem + 1) + x.1 = (2 * rVal + 0) * 2 ^ rem + x.1 :=
            congrArg (· + x.1) (by rw [pow_succ']; ring)
          simp only [hpow]
        · rw [dif_neg h]; dsimp only
          have hpow : rVal * 2 ^ (rem + 1) + x.1 = (2 * rVal + 1) * 2 ^ rem + (x.1 - 2 ^ rem) := by
            have h2 : 2 ^ (rem + 1) = 2 * 2 ^ rem := pow_succ' 2 rem
            have h3 : rVal * 2 ^ (rem + 1) = (2 * rVal) * 2 ^ rem := by rw [h2]; ring
            have h4 : (2 * rVal + 1) * 2 ^ rem = (2 * rVal) * 2 ^ rem + 2 ^ rem := by ring
            omega
          simp only [hpow])]
      rw [Fintype.sum_sum_type]
  obtain ⟨hhL, hevL⟩ := hloop kp 0 le_rfl (by simp) sInit.regs
    (by simp [sInit, execPlain, stepPlain, r2, r1])
    (by simp [sInit, execPlain, stepPlain, r2])
    (by simp [sInit, execPlain, stepPlain])
    (by simp [sInit, execPlain, stepPlain])
    (by simp [sInit, execPlain, stepPlain])
    (fuel - 10) (by omega)
  have hsInit_eq : sInit = { st with pc := pc₀ + 10, regs := sInit.regs } := by
    cases st; simp [sInit, execPlain, stepPlain]
  rw [hsInit_eq] at dPre
  refine ⟨dPre.haltsWithin (by omega) hhL, ?_⟩
  rw [dPre.evalCount_eq p (by omega), hevL]
  simp only [zero_mul, zero_add]
  have hcard : (∑ x : Fin (2 ^ kp), if x.1 < acc then (1 : ZMod p) else 0) =
      (((Finset.univ.filter (fun x : Fin (2 ^ kp) => x.1 < acc)).card : ℕ) : ZMod p) := by
    rw [Finset.sum_boole]
  rw [hcard]
  have hfilt : (Finset.univ.filter (fun x : Fin (2 ^ kp) => x.1 < acc)).card = acc := by
    have hbij : (Finset.univ.filter (fun x : Fin (2 ^ kp) => x.1 < acc)).card = (Finset.univ : Finset (Fin acc)).card :=
      Finset.card_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun y _ => ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
    rw [hbij, Finset.card_fin]
  rw [hfilt]

/-! ## Section 5b: Phase 5 (`evalB` + Zero `batchBuf` + Flush Dispatch) -/

/-- Flat sub-block 5a (len 16): guess `B_E` internal edge bits into `edgeBuf[0 .. B_E - 1]`. -/
private def phase5aProg (pc₀ : ℕ) : RAMProgram :=
  [ .loadImm 6 7, .add 6 7 6, .loadMem 0 6,
    .loadMem 6 7, .loadImm 1 14, .add 6 6 1, .loadMem 1 6,
    .loadImm 3 0,
    .loadImm 4 1,
    .branchLt 3 1 (pc₀ + 11),
    .branchLt 3 4 (pc₀ + 16),
    .guessBit 2,
    .storeMem 0 2,
    .add 0 0 4,
    .sub 1 1 4,
    .branchLt 3 4 (pc₀ + 9) ]

/-- Flat sub-block 5b-init (len 15): initialize `v := 0`, `vPtr := memBound + B_ptr`. -/
private def phase5bInitProg : RAMProgram :=
  [ .loadImm 0 0,
    .loadImm 6 16, .add 6 7 6, .storeMem 6 0,
    .loadImm 6 0, .add 6 7 6, .loadMem 0 6,
    .loadMem 6 7, .loadImm 1 15, .add 6 6 1, .loadMem 1 6,
    .add 0 0 1,
    .loadImm 6 18, .add 6 7 6, .storeMem 6 0 ]

/-- Flat sub-block 5b-head (len 20): check `v < B_V`, load `vPtr` & `deg`, init port loop. -/
private def phase5bHeadProg (pcV pcAfterV : ℕ) : RAMProgram :=
  [ .loadImm 6 16, .add 6 7 6, .loadMem 0 6,
    .loadMem 6 7, .loadImm 1 13, .add 6 6 1, .loadMem 1 6,
    .branchLt 0 1 (pcV + 11),
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 pcAfterV,
    .loadImm 6 18, .add 6 7 6, .loadMem 3 6,
    .loadMem 0 3,
    .loadImm 1 1,
    .add 3 3 1,
    .loadImm 1 0,
    .loadImm 2 0,
    .loadImm 4 1 ]

/-- Flat sub-block 5b-port (len 30): evaluate 3-bit `mask` from `deg ≤ 3` ports. -/
private def phase5bPortProg (pcP : ℕ) : RAMProgram :=
  [ .branchLt 2 0 (pcP + 4),
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 (pcP + 30),
    .loadMem 5 3,
    .loadImm 6 1,
    .add 3 3 6,
    .branchLt 5 6 (pcP + 13),
    .loadImm 6 6, .add 6 7 6, .loadMem 5 6,
    .loadImm 6 0,
    .branchLt 6 5 (pcP + 16),
    .loadImm 6 7, .add 6 7 6, .loadMem 5 6,
    .loadMem 6 3,
    .add 5 5 6,
    .loadMem 5 5,
    .loadImm 6 0,
    .branchLt 6 5 (pcP + 22),
    .branchLt 6 4 (pcP + 23),
    .add 1 1 4,
    .loadImm 6 1,
    .add 3 3 6,
    .add 2 2 6,
    .add 4 4 4,
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 pcP ]

/-- Flat sub-block 5b-mul (len 27): load `tv := mem[vPtr + 7 + mask]`, update `acc := (acc * tv) % p`. -/
private def phase5bMulProg (pcV : ℕ) : RAMProgram :=
  [ .loadImm 6 18, .add 6 7 6, .loadMem 0 6,
    .loadImm 2 7,
    .add 0 0 2,
    .add 0 0 1,
    .loadMem 1 0,
    .loadImm 6 8, .add 6 7 6, .loadMem 0 6,
    .loadMem 6 7, .loadImm 2 11, .add 6 6 2, .loadMem 2 6,
    .loadImm 3 0, .loadImm 4 0, .loadImm 5 1,
    .branchLt 4 1 (pcV + 69), .branchLt 4 5 (pcV + 74),
    .add 3 3 0, .branchLt 3 2 (pcV + 72), .sub 3 3 2,
    .sub 1 1 5, .branchLt 4 5 (pcV + 67),
    .loadImm 6 8, .add 6 7 6, .storeMem 6 3 ]

/-- Flat sub-block 5b-adv (len 19): advance `vPtr += 16`, `v += 1`, jump back to `pcV`. -/
private def phase5bAdvProg (pcV : ℕ) : RAMProgram :=
  [ .loadImm 6 18, .add 6 7 6, .loadMem 0 6,
    .loadImm 1 16,
    .add 0 0 1,
    .loadImm 6 18, .add 6 7 6, .storeMem 6 0,
    .loadImm 6 16, .add 6 7 6, .loadMem 0 6,
    .loadImm 1 1,
    .add 0 0 1,
    .loadImm 6 16, .add 6 7 6, .storeMem 6 0,
    .loadImm 5 0, .loadImm 6 1, .branchLt 5 6 pcV ]

/-- Flat sub-block 5c (len 20): zero `batchBuf[0 .. j * ℓ - 1]` and dispatch on `isFinal`. -/
private def phase5cProg (pcAfterV afterMidFlushPc : ℕ) : RAMProgram :=
  [ .loadImm 6 6, .add 6 7 6, .loadMem 0 6,
    .loadMem 6 7, .loadImm 1 17, .add 6 6 1, .loadMem 1 6,
    .loadImm 2 0, .loadImm 3 1,
    .branchLt 2 1 (pcAfterV + 11), .branchLt 2 3 (pcAfterV + 15),
    .storeMem 0 2, .add 0 0 3, .sub 1 1 3, .branchLt 2 3 (pcAfterV + 9),
    .loadImm 6 19, .add 6 7 6, .loadMem 0 6,
    .loadImm 1 1,
    .branchLt 0 1 afterMidFlushPc ]

/-- Phase 5 (length `147`): concatenation of the 7 flat sub-blocks. -/
private def phase5Prog (pc₀ afterMidFlushPc : ℕ) : RAMProgram :=
  let pcV := pc₀ + 31
  let pcP := pcV + 20
  let pcAfterV := pcV + 96
  phase5aProg pc₀ ++ (phase5bInitProg ++ (phase5bHeadProg pcV pcAfterV ++
    (phase5bPortProg pcP ++ (phase5bMulProg pcV ++ (phase5bAdvProg pcV ++
      phase5cProg pcAfterV afterMidFlushPc)))))

private lemma phase5Prog_length (pc₀ afterMidFlushPc : ℕ) :
    (phase5Prog pc₀ afterMidFlushPc).length = 147 := by
  simp [phase5Prog, phase5aProg, phase5bInitProg, phase5bHeadProg, phase5bPortProg,
    phase5bMulProg, phase5bAdvProg, phase5cProg]

private lemma flatSubAt {prog blk : RAMProgram} {base off : ℕ}
    (hAt : progAt prog base blk) (sub : RAMProgram) (hle : off + sub.length ≤ blk.length)
    (hsub : ∀ i (hi : i < sub.length), blk[off + i]'(by omega) = sub[i]) :
    progAt prog (base + off) sub := fun i hi => by
  have := hAt (off + i) (by omega)
  rw [← add_assoc] at this; rw [this, hsub i hi]

private lemma phase5_split {prog : RAMProgram} {pc₀ afterMidFlushPc : ℕ}
    (hAt : progAt prog pc₀ (phase5Prog pc₀ afterMidFlushPc)) :
    let pcV := pc₀ + 31
    let pcP := pcV + 20
    let pcAfterV := pcV + 96
    progAt prog pc₀ (phase5aProg pc₀) ∧
    progAt prog (pc₀ + 16) phase5bInitProg ∧
    progAt prog pcV (phase5bHeadProg pcV pcAfterV) ∧
    progAt prog pcP (phase5bPortProg pcP) ∧
    progAt prog (pcV + 50) (phase5bMulProg pcV) ∧
    progAt prog (pcV + 77) (phase5bAdvProg pcV) ∧
    progAt prog pcAfterV (phase5cProg pcAfterV afterMidFlushPc) := by
  unfold phase5Prog at hAt
  obtain ⟨h5a, h1⟩ := progAt_split hAt
  obtain ⟨h5bI, h2⟩ := progAt_split h1
  obtain ⟨h5bH, h3⟩ := progAt_split h2
  obtain ⟨h5bP, h4⟩ := progAt_split h3
  obtain ⟨h5bM, h5⟩ := progAt_split h4
  obtain ⟨h5bA, h5c⟩ := progAt_split h5
  have l1 : (phase5aProg pc₀).length = 16 := rfl
  have l2 : phase5bInitProg.length = 15 := rfl
  have l3 : (phase5bHeadProg (pc₀ + 31) (pc₀ + 31 + 96)).length = 20 := rfl
  have l4 : (phase5bPortProg (pc₀ + 31 + 20)).length = 30 := rfl
  have l5 : (phase5bMulProg (pc₀ + 31)).length = 27 := rfl
  have l6 : (phase5bAdvProg (pc₀ + 31)).length = 19 := rfl
  rw [l1] at h5bI h2 h5bH h3 h5bP h4 h5bM h5 h5bA h5c
  rw [l2] at h5bH h3 h5bP h4 h5bM h5 h5bA h5c
  rw [show pc₀ + 16 + 15 = pc₀ + 31 by omega] at h5bH h3 h5bP h4 h5bM h5 h5bA h5c
  rw [l3] at h5bP h4 h5bM h5 h5bA h5c
  rw [l4] at h5bM h5 h5bA h5c
  rw [show pc₀ + 31 + 20 + 30 = pc₀ + 31 + 50 by omega] at h5bM h5 h5bA h5c
  rw [l5] at h5bA h5c
  rw [show pc₀ + 31 + 50 + 27 = pc₀ + 31 + 77 by omega] at h5bA h5c
  rw [l6] at h5c
  rw [show pc₀ + 31 + 77 + 19 = pc₀ + 31 + 96 by omega] at h5c
  exact ⟨h5a, h5bI, h5bH, h5bP, h5bM, h5bA, h5c⟩

/-- Part 5a: guessing `B_E` edge bits sums any continuation over `edgeA : Fin B_E → Bool`. -/
private lemma phase5_guessEdges (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pc₀ SBase memBound edgeBufBase B_E : ℕ}
    (hAt : progAt prog pc₀ (phase5aProg pc₀))
    (hSBase : SBase + 32 ≤ edgeBufBase) (hDisj : memBound + 19 ≤ SBase)
    (hEB : edgeBufBase + B_E < 2 ^ w)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmEB : st.mem (SBase + 7) = BitVec.ofNat w edgeBufBase)
    (hmBE : st.mem (memBound + 14) = BitVec.ofNat w B_E)
    (remFuel : ℕ) (val : (Fin B_E → Bool) → ZMod p)
    (hCont : ∀ (edgeA : Fin B_E → Bool) (regs : Fin 8 → BitVec w),
      regs 7 = BitVec.ofNat w SBase →
      let stC : RAMState w :=
        { st with
          pc := pc₀ + 16
          regs := regs
          mem := fun a =>
            if h : edgeBufBase ≤ a ∧ a < edgeBufBase + B_E then
              if edgeA ⟨a - edgeBufBase, by omega⟩ then BitVec.ofNat w 1 else 0
            else st.mem a }
      haltsWithin prog remFuel stC ∧ evalCount p prog remFuel stC = val edgeA)
    (fuel : ℕ) (hfuel : 6 * B_E + 11 + remFuel ≤ fuel) :
    haltsWithin prog fuel st ∧ evalCount p prog fuel st = ∑ edgeA : Fin B_E → Bool, val edgeA := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  -- Prefix pc₀ .. pc₀ + 9
  have d1 := detExec_loadVar (dst := 0) (idx := 7) (SBase := SBase) (by decide) (by decide)
    (by simpa using flatSubAt hAt (off := 0) (loadVar 0 7) (by simp [phase5aProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl))
    st hpc hh hr7 (by omega)
  rw [hmEB] at d1
  let r1 := Function.update (Function.update st.regs 6 (BitVec.ofNat w (SBase + 7))) 0 (BitVec.ofNat w edgeBufBase)
  have d2 := detExec_loadTape (dst := 1) (idx := 14) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
    (flatSubAt hAt (off := 3) (loadTape 1 14) (by simp [phase5aProg, loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl))
    { st with pc := pc₀ + 3, regs := r1 } rfl hh (by simp [r1, hr7]) (by omega) hmB (by omega)
  rw [show ({ st with pc := pc₀ + 3, regs := r1 } : RAMState w).mem (memBound + 14) = BitVec.ofNat w B_E from hmBE] at d2
  let r2 := Function.update (Function.update r1 6 (BitVec.ofNat w (memBound + 14))) 1 (BitVec.ofNat w B_E)
  have d3 := detExec_plainSeq [.loadImm 3 0, .loadImm 4 1]
    (flatSubAt hAt (off := 7) [.loadImm 3 0, .loadImm 4 1] (by simp [phase5aProg]) (fun i hi => by simp at hi; interval_cases i <;> rfl))
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
    { st with pc := pc₀ + 7, regs := r2 } rfl hh
  let sInit := execPlain [.loadImm 3 0, .loadImm 4 1] { st with pc := pc₀ + 7, regs := r2 }
  have dPre : DetExec prog 9 st { st with pc := pc₀ + 9, regs := sInit.regs } := by
    have h := (d1.trans (by simpa [r1, add_assoc] using d2)).trans (by simpa [r2, add_assoc] using d3)
    have hEq : execPlain [.loadImm 3 0, .loadImm 4 1] { st with pc := pc₀ + 7, regs := r2 } =
        { st with pc := pc₀ + 9, regs := sInit.regs } := by
      cases st; simp [sInit, execPlain, stepPlain]
    simpa [r2, hEq] using h
  have hg9 : prog[pc₀ + 9]? = some (.branchLt 3 1 (pc₀ + 11)) := progAt_getElem? hAt (by simp [phase5aProg]) _ rfl
  have hg10 : prog[pc₀ + 10]? = some (.branchLt 3 4 (pc₀ + 16)) := progAt_getElem? hAt (by simp [phase5aProg]) _ rfl
  have hg11 : prog[pc₀ + 11]? = some (.guessBit 2) := progAt_getElem? hAt (by simp [phase5aProg]) _ rfl
  have hg15 : prog[pc₀ + 15]? = some (.branchLt 3 4 (pc₀ + 9)) := progAt_getElem? hAt (by simp [phase5aProg]) _ rfl
  have hBodyAt : progAt prog (pc₀ + 12) [.storeMem 0 2, .add 0 0 4, .sub 1 1 4] :=
    flatSubAt hAt (off := 12) [.storeMem 0 2, .add 0 0 4, .sub 1 1 4] (by simp [phase5aProg]) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  -- Induction on remaining edge bits `rem` (`idx + rem = B_E`)
  have hloop : ∀ (rem idx : ℕ) (hidx : idx + rem = B_E),
      ∀ (pref : Fin idx → Bool) (regs : Fin 8 → BitVec w),
        regs 0 = BitVec.ofNat w (edgeBufBase + idx) → regs 1 = BitVec.ofNat w rem →
        regs 3 = BitVec.ofNat w 0 → regs 4 = BitVec.ofNat w 1 → regs 7 = BitVec.ofNat w SBase →
        ∀ f, 6 * rem + 2 + remFuel ≤ f →
          let memI : ℕ → BitVec w := fun a =>
            if h : edgeBufBase ≤ a ∧ a < edgeBufBase + idx then
              if pref ⟨a - edgeBufBase, by omega⟩ then BitVec.ofNat w 1 else 0
            else st.mem a
          let stL : RAMState w := { st with pc := pc₀ + 9, regs := regs, mem := memI }
          haltsWithin prog f stL ∧
          evalCount p prog f stL =
            ∑ suf : Fin rem → Bool, val fun e =>
              if h : e.1 < idx then pref ⟨e.1, h⟩ else suf ⟨e.1 - idx, by omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro idx hidx pref regs _ hr1 hr3 hr4 hr7' f hf
      dsimp only
      have hidxE : idx = B_E := by omega
      let memI : ℕ → BitVec w := fun a =>
        if h : edgeBufBase ≤ a ∧ a < edgeBufBase + idx then
          if pref ⟨a - edgeBufBase, by omega⟩ then BitVec.ofNat w 1 else 0
        else st.mem a
      let s0 : RAMState w := { st with pc := pc₀ + 9, regs := regs, mem := memI }
      have dA : DetExec prog 1 s0 { s0 with pc := pc₀ + 10 } := by
        have hge : ¬ (s0.regs 3).toNat < (s0.regs 1).toNat := by simp [s0, hr3, hr1, h0nat]
        simpa [s0, add_assoc] using detExec_branchLt_false (st := s0) hh (by simpa [s0] using hg9) hge
      have dB : DetExec prog 1 { s0 with pc := pc₀ + 10 } { s0 with pc := pc₀ + 16 } := by
        have hlt : (s0.regs 3).toNat < (s0.regs 4).toNat := by simp [s0, hr3, hr4, h0nat, h1nat]
        exact detExec_branchLt_true (st := { s0 with pc := pc₀ + 10 }) hh (by simpa [s0] using hg10) hlt
      let edgeA : Fin B_E → Bool := fun e => pref ⟨e.1, by omega⟩
      have hmemEq : memI = fun a =>
          if h : edgeBufBase ≤ a ∧ a < edgeBufBase + B_E then
            if edgeA ⟨a - edgeBufBase, by omega⟩ then BitVec.ofNat w 1 else 0
          else st.mem a := by
        funext a; simp only [memI, edgeA, hidxE]
      obtain ⟨hhC, hevC⟩ := hCont edgeA regs hr7'
      have hdet2 : DetExec prog 2 s0
          { st with
            pc := pc₀ + 16
            regs := regs
            mem := fun a =>
              if h : edgeBufBase ≤ a ∧ a < edgeBufBase + B_E then
                if edgeA ⟨a - edgeBufBase, by omega⟩ then BitVec.ofNat w 1 else 0
              else st.mem a } := by
        simpa [s0, hmemEq] using dA.trans dB
      refine ⟨hdet2.haltsWithin (by omega) (haltsWithin_mono prog (by omega) hhC), ?_⟩
      rw [hdet2.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p prog hhC (by omega), hevC]
      rw [Finset.univ_unique, Finset.sum_singleton]
      congr 1; funext e; simp [edgeA, show e.1 < idx by omega]
    | succ rem ih =>
      intro idx hidx pref regs hr0 hr1 hr3 hr4 hr7' f hf
      dsimp only
      let memI : ℕ → BitVec w := fun a =>
        if h : edgeBufBase ≤ a ∧ a < edgeBufBase + idx then
          if pref ⟨a - edgeBufBase, by omega⟩ then BitVec.ofNat w 1 else 0
        else st.mem a
      let s0 : RAMState w := { st with pc := pc₀ + 9, regs := regs, mem := memI }
      have dA : DetExec prog 1 s0 { s0 with pc := pc₀ + 11 } := by
        have hlt : (s0.regs 3).toNat < (s0.regs 1).toNat := by
          rw [show s0.regs 3 = BitVec.ofNat w 0 from hr3, show s0.regs 1 = BitVec.ofNat w (rem + 1) from hr1,
              h0nat, bv_toNat_ofNat_lt (by omega)]; omega
        exact detExec_branchLt_true (st := s0) hh (by simpa [s0] using hg9) hlt
      have hbranch : ∀ (c : Bool),
          let bitV : BitVec w := if c then BitVec.ofNat w 1 else 0
          let sG : RAMState w := { s0 with pc := pc₀ + 12, regs := Function.update regs 2 bitV }
          let pref' : Fin (idx + 1) → Bool := fun j => if h : j.1 < idx then pref ⟨j.1, h⟩ else c
          haltsWithin prog (f - 2) sG ∧
          evalCount p prog (f - 2) sG =
            ∑ suf : Fin rem → Bool, val fun e =>
              if h : e.1 < idx + 1 then pref' ⟨e.1, h⟩ else suf ⟨e.1 - (idx + 1), by omega⟩ := by
        intro c
        dsimp only
        let bitV : BitVec w := if c then BitVec.ofNat w 1 else 0
        let sG : RAMState w := { s0 with pc := pc₀ + 12, regs := Function.update regs 2 bitV }
        let pref' : Fin (idx + 1) → Bool := fun j => if h : j.1 < idx then pref ⟨j.1, h⟩ else c
        have dB := detExec_plainSeq [.storeMem 0 2, .add 0 0 4, .sub 1 1 4] hBodyAt
          (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl) sG rfl hh
        let sB := execPlain [.storeMem 0 2, .add 0 0 4, .sub 1 1 4] sG
        have hsub1 : BitVec.ofNat w (rem + 1) - BitVec.ofNat w 1 = BitVec.ofNat w rem := by
          simpa [Nat.add_sub_cancel] using bv_ofNat_sub (w := w) (a := rem + 1) (b := 1) (by omega) (by omega)
        have hsB_props : sB.pc = pc₀ + 15 ∧ sB.halted = false ∧
            sB.regs 0 = BitVec.ofNat w (edgeBufBase + (idx + 1)) ∧ sB.regs 1 = BitVec.ofNat w rem ∧
            sB.regs 3 = BitVec.ofNat w 0 ∧ sB.regs 4 = BitVec.ofNat w 1 ∧ sB.regs 7 = BitVec.ofNat w SBase ∧
            sB.mem = fun a =>
              if h : edgeBufBase ≤ a ∧ a < edgeBufBase + (idx + 1) then
                if pref' ⟨a - edgeBufBase, by omega⟩ then BitVec.ofNat w 1 else 0
              else st.mem a := by
          refine ⟨by simp [sB, execPlain, stepPlain, sG], by simp [sB, execPlain, stepPlain, sG, s0, hh],
            by simp [sB, execPlain, stepPlain, sG, hr0, hr4, bv_ofNat_add, add_assoc],
            by simp [sB, execPlain, stepPlain, sG, hr1, hr4, hsub1],
            by simp [sB, execPlain, stepPlain, sG, hr3],
            by simp [sB, execPlain, stepPlain, sG, hr4],
            by simp [sB, execPlain, stepPlain, sG, hr7'], ?_⟩
          have hmUpd : sB.mem = Function.update memI (edgeBufBase + idx) bitV := by
            simp only [sB, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, sG, s0,
              hr0, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
              bv_toNat_ofNat_lt (show edgeBufBase + idx < 2 ^ w by omega)]
          rw [hmUpd]; funext a
          by_cases ha : a = edgeBufBase + idx
          · subst ha
            simp only [Function.update_self, show edgeBufBase ≤ edgeBufBase + idx ∧ edgeBufBase + idx < edgeBufBase + (idx + 1) by omega,
              and_self, dite_true, pref', show edgeBufBase + idx - edgeBufBase = idx by omega, lt_irrefl, dite_false, bitV]
          · rw [Function.update_of_ne ha]; dsimp only [memI, pref']
            by_cases h1 : edgeBufBase ≤ a ∧ a < edgeBufBase + idx
            · rw [dif_pos h1, dif_pos (by omega)]
              simp only [dif_pos (show a - edgeBufBase < idx by omega)]
            · rw [dif_neg h1, dif_neg (by omega)]
        obtain ⟨hBpc, hBh, hB0, hB1, hB3, hB4, hB7, hBmem⟩ := hsB_props
        have dBack : DetExec prog 1 sB { st with pc := pc₀ + 9, regs := sB.regs, mem := sB.mem } := by
          have hlt : (sB.regs 3).toNat < (sB.regs 4).toNat := by simp [hB3, hB4, h0nat, h1nat]
          have := detExec_branchLt_true hBh (by rw [hBpc]; exact hg15) hlt
          have hseq : { sB with pc := pc₀ + 9 } = { st with pc := pc₀ + 9, regs := sB.regs, mem := sB.mem } := by
            cases st; simp [sB, execPlain, stepPlain, sG, s0]
          rwa [hseq] at this
        have hdet4 : DetExec prog 4 sG { st with pc := pc₀ + 9, regs := sB.regs, mem := sB.mem } := dB.trans dBack
        obtain ⟨hh_ih, hev_ih⟩ := ih (idx + 1) (by omega) pref' sB.regs hB0 hB1 hB3 hB4 hB7 (f - 2 - 4) (by omega)
        rw [← hBmem] at hh_ih hev_ih
        refine ⟨hdet4.haltsWithin (by omega) hh_ih, ?_⟩
        rw [hdet4.evalCount_eq p (by omega), hev_ih]
      have hGF := hbranch false
      have hGT := hbranch true
      have hhGuess : haltsWithin prog (f - 1) { s0 with pc := pc₀ + 11 } :=
        haltsWithin_guessStep hh (by simpa [s0] using hg11) (by omega)
          (by simpa [s0, Nat.sub_sub, add_assoc] using hGF.1)
          (by simpa [s0, Nat.sub_sub, add_assoc] using hGT.1)
      refine ⟨dA.haltsWithin (by omega) hhGuess, ?_⟩
      rw [dA.evalCount_eq p (by omega),
          evalCount_guessStep p (st := { s0 with pc := pc₀ + 11 }) hh (by simpa [s0] using hg11) (by omega)]
      simp only [s0, Nat.sub_sub, show 1 + 1 = 2 by rfl, show pc₀ + 11 + 1 = pc₀ + 12 by omega]
      rw [show ({ s0 with pc := pc₀ + 12, regs := Function.update regs 2 0 } : RAMState w) =
            { s0 with pc := pc₀ + 12, regs := Function.update regs 2 (if false then BitVec.ofNat w 1 else 0) } from rfl,
          show ({ s0 with pc := pc₀ + 12, regs := Function.update regs 2 (BitVec.ofNat w 1) } : RAMState w) =
            { s0 with pc := pc₀ + 12, regs := Function.update regs 2 (if true then BitVec.ofNat w 1 else 0) } from rfl]
      rw [hGF.2, hGT.2]
      symm
      rw [Fintype.sum_equiv (finSuccEquiv rem) _
        (fun pr : Bool × (Fin rem → Bool) =>
          val fun e => if h : e.1 < idx then pref ⟨e.1, h⟩ else (finSuccEquiv rem).symm pr ⟨e.1 - idx, by omega⟩)
        (fun f => by simp only [Equiv.symm_apply_apply])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun suf _ => congrArg val (funext fun e => ?_)
      · by_cases h1 : e.1 < idx
        · simp [h1, show e.1 < idx + 1 by omega]
        · by_cases h2 : e.1 = idx
          · simp [h1, h2, finSuccEquiv]
          · have hlt : ¬ e.1 < idx + 1 := by omega
            have hsub : e.1 - idx = (e.1 - (idx + 1)) + 1 := by omega
            simp only [dif_neg h1, dif_neg hlt, finSuccEquiv, Equiv.coe_fn_symm_mk]
            have hfin : (⟨e.1 - idx, by omega⟩ : Fin (rem + 1)) = (⟨e.1 - (idx + 1), by omega⟩ : Fin rem).succ := Fin.ext hsub
            rw [hfin, Fin.cases_succ]
      · by_cases h1 : e.1 < idx
        · simp [h1, show e.1 < idx + 1 by omega]
        · by_cases h2 : e.1 = idx
          · simp [h1, h2, finSuccEquiv]
          · have hlt : ¬ e.1 < idx + 1 := by omega
            have hsub : e.1 - idx = (e.1 - (idx + 1)) + 1 := by omega
            simp only [dif_neg h1, dif_neg hlt, finSuccEquiv, Equiv.coe_fn_symm_mk]
            have hfin : (⟨e.1 - idx, by omega⟩ : Fin (rem + 1)) = (⟨e.1 - (idx + 1), by omega⟩ : Fin rem).succ := Fin.ext hsub
            rw [hfin, Fin.cases_succ]
  obtain ⟨hhL, hevL⟩ := hloop B_E 0 (by omega) Fin.elim0 sInit.regs
    (by simp [sInit, execPlain, stepPlain, r2, r1])
    (by simp [sInit, execPlain, stepPlain, r2])
    (by simp [sInit, execPlain, stepPlain])
    (by simp [sInit, execPlain, stepPlain])
    (by simp [sInit, execPlain, stepPlain, r2, r1, hr7])
    (fuel - 9) (by omega)
  have hhL' : haltsWithin prog (fuel - 9) { st with pc := pc₀ + 9, regs := sInit.regs } := by
    convert hhL using 1
    congr 1; funext a; rw [dif_neg (by omega)]
  have hevL' : evalCount p prog (fuel - 9) { st with pc := pc₀ + 9, regs := sInit.regs } =
      ∑ suf : Fin B_E → Bool, val fun e => if h : e.1 < 0 then Fin.elim0 ⟨e.1, h⟩ else suf ⟨e.1 - 0, by omega⟩ := by
    convert hevL using 1
    congr 1; congr 1; funext a; rw [dif_neg (by omega)]
  refine ⟨dPre.haltsWithin (by omega) hhL', ?_⟩
  rw [dPre.evalCount_eq p (by omega), hevL']
  exact Finset.sum_congr rfl fun edgeA _ => congrArg val (funext fun e => by simp)

/-- Part 5b port loop (`pcP`, length `30`): evaluates `mask = bitsToNat portBits` for one vertex `v`. -/
private lemma phase5_portLoop {w : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pcP SBase batchBufBase edgeBufBase vPtr : ℕ}
    (hAt : progAt prog pcP (phase5bPortProg pcP))
    (hBpos : 0 < batchBufBase) (hSBase : SBase + 32 < 2 ^ w)
    {nExt B_E : ℕ} (hBB : batchBufBase + nExt < 2 ^ w) (hEB : edgeBufBase + B_E < 2 ^ w)
    (hvPtr : vPtr + 16 < 2 ^ w)
    (deg : ℕ) (hdeg : deg ≤ 3)
    (wire : Fin deg → Fin B_E ⊕ Fin nExt)
    (edgeA : Fin B_E → Bool) (batchA : Fin nExt → Bool)
    (st : RAMState w) (hh : st.halted = false)
    (hmBB : st.mem (SBase + 6) = BitVec.ofNat w batchBufBase)
    (hmEB : st.mem (SBase + 7) = BitVec.ofNat w edgeBufBase)
    (hmEdge : ∀ e : Fin B_E, st.mem (edgeBufBase + e.1) = if edgeA e then BitVec.ofNat w 1 else 0)
    (hmBatch : ∀ x : Fin nExt, st.mem (batchBufBase + x.1) = if batchA x then BitVec.ofNat w 1 else 0)
    (hmPorts : ∀ r : Fin deg,
      match wire r with
      | Sum.inl e => st.mem (vPtr + 1 + 2 * r.1) = BitVec.ofNat w 0 ∧ st.mem (vPtr + 1 + 2 * r.1 + 1) = BitVec.ofNat w e.1
      | Sum.inr x => st.mem (vPtr + 1 + 2 * r.1) = BitVec.ofNat w 1 ∧ st.mem (vPtr + 1 + 2 * r.1 + 1) = BitVec.ofNat w x.1)
    (regs : Fin 8 → BitVec w)
    (hr0 : regs 0 = BitVec.ofNat w deg) (hr1 : regs 1 = BitVec.ofNat w 0)
    (hr2 : regs 2 = BitVec.ofNat w 0) (hr3 : regs 3 = BitVec.ofNat w (vPtr + 1))
    (hr4 : regs 4 = BitVec.ofNat w 1) (hr7 : regs 7 = BitVec.ofNat w SBase) :
    ∃ steps regs', steps ≤ 95 ∧
      regs' 1 = BitVec.ofNat w (bitsToNat fun r : Fin deg => Sum.elim edgeA batchA (wire r)) ∧
      regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog steps { st with pc := pcP, regs := regs } { st with pc := pcP + 30, regs := regs' } := by
  have h0nat : (BitVec.ofNat w 0).toNat = 0 := by simp
  have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
  have h2w : 16 < 2 ^ w := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hw; omega
  have hg0 : prog[pcP + 0]? = some (.branchLt 2 0 (pcP + 4)) := progAt_getElem? hAt (by simp [phase5bPortProg]) _ rfl
  have hgJ1 : progAt prog (pcP + 1) (jmp (pcP + 30)) :=
    flatSubAt hAt (off := 1) (jmp (pcP + 30)) (by simp [phase5bPortProg, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  have hgSeq1 : progAt prog (pcP + 4) [.loadMem 5 3, .loadImm 6 1, .add 3 3 6] :=
    flatSubAt hAt (off := 4) [.loadMem 5 3, .loadImm 6 1, .add 3 3 6] (by simp [phase5bPortProg]) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hg7 : prog[pcP + 7]? = some (.branchLt 5 6 (pcP + 13)) := progAt_getElem? hAt (by simp [phase5bPortProg]) _ rfl
  have hgLV6 : progAt prog (pcP + 8) (loadVar 5 6) :=
    flatSubAt hAt (off := 8) (loadVar 5 6) (by simp [phase5bPortProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hg11 : prog[pcP + 11]? = some (.loadImm 6 0) := progAt_getElem? hAt (by simp [phase5bPortProg]) _ rfl
  have hg12 : prog[pcP + 12]? = some (.branchLt 6 5 (pcP + 16)) := progAt_getElem? hAt (by simp [phase5bPortProg]) _ rfl
  have hgLV7 : progAt prog (pcP + 13) (loadVar 5 7) :=
    flatSubAt hAt (off := 13) (loadVar 5 7) (by simp [phase5bPortProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hgSeq2 : progAt prog (pcP + 16) [.loadMem 6 3, .add 5 5 6, .loadMem 5 5, .loadImm 6 0] :=
    flatSubAt hAt (off := 16) [.loadMem 6 3, .add 5 5 6, .loadMem 5 5, .loadImm 6 0] (by simp [phase5bPortProg]) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hg20 : prog[pcP + 20]? = some (.branchLt 6 5 (pcP + 22)) := progAt_getElem? hAt (by simp [phase5bPortProg]) _ rfl
  have hg21 : prog[pcP + 21]? = some (.branchLt 6 4 (pcP + 23)) := progAt_getElem? hAt (by simp [phase5bPortProg]) _ rfl
  have hg22 : prog[pcP + 22]? = some (.add 1 1 4) := progAt_getElem? hAt (by simp [phase5bPortProg]) _ rfl
  have hgSeq3 : progAt prog (pcP + 23) [.loadImm 6 1, .add 3 3 6, .add 2 2 6, .add 4 4 4] :=
    flatSubAt hAt (off := 23) [.loadImm 6 1, .add 3 3 6, .add 2 2 6, .add 4 4 4] (by simp [phase5bPortProg]) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hgJ2 : progAt prog (pcP + 27) (jmp pcP) :=
    flatSubAt hAt (off := 27) (jmp pcP) (by simp [phase5bPortProg, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  -- Induction on remaining ports `rem` (`r + rem = deg`)
  have hloop : ∀ (rem r mask : ℕ) (hrr : r + rem = deg), mask < 2 ^ r →
      ∀ (rI : Fin 8 → BitVec w),
        rI 0 = BitVec.ofNat w deg → rI 1 = BitVec.ofNat w mask → rI 2 = BitVec.ofNat w r →
        rI 3 = BitVec.ofNat w (vPtr + 1 + 2 * r) → rI 4 = BitVec.ofNat w (2 ^ r) →
        rI 7 = BitVec.ofNat w SBase →
        ∃ steps regs', steps ≤ 26 * rem + 4 ∧
          regs' 1 = BitVec.ofNat w (mask + ∑ k : Fin rem,
            if Sum.elim edgeA batchA (wire ⟨r + k.1, by omega⟩) then 2 ^ (r + k.1) else 0) ∧
          regs' 7 = BitVec.ofNat w SBase ∧
          DetExec prog steps { st with pc := pcP, regs := rI } { st with pc := pcP + 30, regs := regs' } := by
    intro rem
    induction rem with
    | zero =>
      intro r mask hr _ rI hr0' hr1' hr2' _ _ hr7'
      have hrd : r = deg := by omega
      let s0 : RAMState w := { st with pc := pcP, regs := rI }
      have d1 : DetExec prog 1 s0 { s0 with pc := pcP + 1 } := by
        have hge : ¬ (s0.regs 2).toNat < (s0.regs 0).toNat := by
          simp [s0, hr2', hr0', hrd, bv_toNat_ofNat_lt (show deg < 2 ^ w by omega)]
        simpa [s0] using detExec_branchLt_false (st := s0) hh (by simpa [s0] using hg0) hge
      have d2 := detExec_jmp (by omega) hgJ1 { s0 with pc := pcP + 1 } rfl hh
      refine ⟨4, _, by omega, ?_, by simp [s0, hr7'], d1.trans d2⟩
      simp [s0, hr1']
    | succ rem ih =>
      intro r mask hr hmask rI hr0' hr1' hr2' hr3' hr4' hr7'
      have h2r_le : 2 ^ r ≤ 8 := by
        have : r ≤ 3 := by omega
        calc 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) this
          _ = 8 := by norm_num
      let s0 : RAMState w := { st with pc := pcP, regs := rI }
      have d1 : DetExec prog 1 s0 { s0 with pc := pcP + 4 } := by
        have hlt : (s0.regs 2).toNat < (s0.regs 0).toNat := by
          rw [show s0.regs 2 = BitVec.ofNat w r from hr2', show s0.regs 0 = BitVec.ofNat w deg from hr0',
              bv_toNat_ofNat_lt (by omega), bv_toNat_ofNat_lt (by omega)]; omega
        exact detExec_branchLt_true (st := s0) hh (by simpa [s0] using hg0) hlt
      have dS1 := detExec_plainSeq [.loadMem 5 3, .loadImm 6 1, .add 3 3 6] hgSeq1
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl)
        { s0 with pc := pcP + 4 } rfl hh
      let s1 := execPlain [.loadMem 5 3, .loadImm 6 1, .add 3 3 6] { s0 with pc := pcP + 4 }
      have hrPort := hmPorts ⟨r, by omega⟩
      let curBit : Bool := Sum.elim edgeA batchA (wire ⟨r, by omega⟩)
      have hBaseStep : ∃ kBase rBase, kBase ≤ 6 ∧
          rBase 0 = BitVec.ofNat w deg ∧ rBase 1 = BitVec.ofNat w mask ∧ rBase 2 = BitVec.ofNat w r ∧
          rBase 3 = BitVec.ofNat w (vPtr + 1 + 2 * r + 1) ∧ rBase 4 = BitVec.ofNat w (2 ^ r) ∧
          rBase 7 = BitVec.ofNat w SBase ∧
          (match wire ⟨r, by omega⟩ with
           | Sum.inl e => rBase 5 = BitVec.ofNat w edgeBufBase ∧ st.mem (vPtr + 1 + 2 * r + 1) = BitVec.ofNat w e.1
           | Sum.inr x => rBase 5 = BitVec.ofNat w batchBufBase ∧ st.mem (vPtr + 1 + 2 * r + 1) = BitVec.ofNat w x.1) ∧
          DetExec prog kBase s1 { st with pc := pcP + 16, regs := rBase } := by
        have hs1_common : s1.pc = pcP + 7 ∧ s1.halted = false ∧ s1.mem = st.mem ∧
            s1.regs 0 = BitVec.ofNat w deg ∧ s1.regs 1 = BitVec.ofNat w mask ∧ s1.regs 2 = BitVec.ofNat w r ∧
            s1.regs 3 = BitVec.ofNat w (vPtr + 1 + 2 * r + 1) ∧ s1.regs 4 = BitVec.ofNat w (2 ^ r) ∧
            s1.regs 5 = st.mem (vPtr + 1 + 2 * r) ∧ s1.regs 6 = BitVec.ofNat w 1 ∧ s1.regs 7 = BitVec.ofNat w SBase := by
          refine ⟨by simp [s1, execPlain, stepPlain, s0], by simp [s1, execPlain, stepPlain, s0, hh],
            by simp [s1, execPlain, stepPlain, s0], by simp [s1, execPlain, stepPlain, s0, hr0'],
            by simp [s1, execPlain, stepPlain, s0, hr1'], by simp [s1, execPlain, stepPlain, s0, hr2'],
            by simp [s1, execPlain, stepPlain, s0, hr3', bv_ofNat_add],
            by simp [s1, execPlain, stepPlain, s0, hr4'],
            by simp [s1, execPlain, stepPlain, s0, hr3', bv_toNat_ofNat_lt (show vPtr + 1 + 2 * r < 2 ^ w by omega)],
            by simp [s1, execPlain, stepPlain, s0], by simp [s1, execPlain, stepPlain, s0, hr7']⟩
        obtain ⟨h1pc, h1h, h1m, h1r0, h1r1, h1r2, h1r3, h1r4, h1r5, h1r6, h1r7⟩ := hs1_common
        cases hw_r : wire ⟨r, by omega⟩ with
        | inl e =>
          rw [hw_r] at hrPort
          have hlt : (s1.regs 5).toNat < (s1.regs 6).toNat := by simp [h1r5, hrPort.1, h1r6, h0nat, h1nat]
          have dBr := detExec_branchLt_true h1h (by rw [h1pc]; exact hg7) hlt
          have dLV := detExec_loadVar (dst := 5) (idx := 7) (SBase := SBase) (by decide) (by decide)
            hgLV7 { s1 with pc := pcP + 13 } rfl h1h h1r7 (by omega)
          rw [show ({ s1 with pc := pcP + 13 } : RAMState w).mem (SBase + 7) = BitVec.ofNat w edgeBufBase by rw [show ({ s1 with pc := pcP + 13 } : RAMState w).mem = st.mem from h1m]; exact hmEB] at dLV
          let rB := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 7))) 5 (BitVec.ofNat w edgeBufBase)
          have hseq : { s1 with pc := pcP + 13 + 3, regs := rB } = { st with pc := pcP + 16, regs := rB } := by
            cases st; simp [s1, execPlain, stepPlain, s0]
          refine ⟨4, rB, by omega, by simp [rB, h1r0], by simp [rB, h1r1], by simp [rB, h1r2],
            by simp [rB, h1r3], by simp [rB, h1r4], by simp [rB, h1r7],
            ⟨by simp [rB], hrPort.2⟩, dBr.trans (by rwa [hseq] at dLV)⟩
        | inr x =>
          rw [hw_r] at hrPort
          have hge : ¬ (s1.regs 5).toNat < (s1.regs 6).toNat := by simp [h1r5, hrPort.1, h1r6, h1nat]
          have dBr : DetExec prog 1 s1 { s1 with pc := pcP + 8 } := by
            simpa [h1pc, add_assoc] using detExec_branchLt_false h1h (by rw [h1pc]; exact hg7) hge
          have dLV := detExec_loadVar (dst := 5) (idx := 6) (SBase := SBase) (by decide) (by decide)
            hgLV6 { s1 with pc := pcP + 8 } rfl h1h h1r7 (by omega)
          rw [show ({ s1 with pc := pcP + 8 } : RAMState w).mem (SBase + 6) = BitVec.ofNat w batchBufBase by rw [show ({ s1 with pc := pcP + 8 } : RAMState w).mem = st.mem from h1m]; exact hmBB] at dLV
          let rA := Function.update (Function.update s1.regs 6 (BitVec.ofNat w (SBase + 6))) 5 (BitVec.ofNat w batchBufBase)
          have dL0 : DetExec prog 1 { s1 with pc := pcP + 11, regs := rA }
              { s1 with pc := pcP + 12, regs := Function.update rA 6 (BitVec.ofNat w 0) } := by
            have := detExec_plain_one (st := { s1 with pc := pcP + 11, regs := rA }) h1h hg11 rfl
            simpa [stepPlain, add_assoc] using this
          let rB := Function.update rA 6 (BitVec.ofNat w 0)
          have dJ : DetExec prog 1 { s1 with pc := pcP + 12, regs := rB } { st with pc := pcP + 16, regs := rB } := by
            have hlt : (rB 6).toNat < (rB 5).toNat := by
              simp only [rB, rA, Function.update_self, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6),
                h0nat, bv_toNat_ofNat_lt (show batchBufBase < 2 ^ w by omega)]
              exact hBpos
            have := detExec_branchLt_true (st := { s1 with pc := pcP + 12, regs := rB }) h1h hg12 hlt
            have hseq : { s1 with pc := pcP + 16, regs := rB } = { st with pc := pcP + 16, regs := rB } := by
              cases st; simp [s1, execPlain, stepPlain, s0]
            rwa [hseq] at this
          refine ⟨6, rB, by omega, by simp [rB, rA, h1r0], by simp [rB, rA, h1r1], by simp [rB, rA, h1r2],
            by simp [rB, rA, h1r3], by simp [rB, rA, h1r4], by simp [rB, rA, h1r7],
            ⟨by simp [rB, rA], hrPort.2⟩,
            ((dBr.trans (by simpa [rA, add_assoc] using dLV)).trans dL0).trans dJ⟩
      obtain ⟨kBase, rBase, hkBase, hB0, hB1, hB2, hB3, hB4, hB7, hB5, dBase⟩ := hBaseStep
      have dS2 := detExec_plainSeq [.loadMem 6 3, .add 5 5 6, .loadMem 5 5, .loadImm 6 0] hgSeq2
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl)
        { st with pc := pcP + 16, regs := rBase } rfl hh
      let s2 := execPlain [.loadMem 6 3, .add 5 5 6, .loadMem 5 5, .loadImm 6 0] { st with pc := pcP + 16, regs := rBase }
      have hs2_bit : s2.regs 5 = if curBit then BitVec.ofNat w 1 else 0 := by
        have hstep : ∀ (wval : Fin B_E ⊕ Fin nExt), wire ⟨r, by omega⟩ = wval →
            s2.regs 5 = if Sum.elim edgeA batchA wval then BitVec.ofNat w 1 else 0 := by
          intro wval hw_r
          cases wval with
          | inl e =>
            rw [hw_r] at hB5
            simp only [s2, execPlain, List.foldl_cons, List.foldl_nil, stepPlain,
              hB3, hB5.1, hB5.2, bv_toNat_ofNat_lt (show vPtr + 1 + 2 * r + 1 < 2 ^ w by omega),
              bv_ofNat_add, bv_toNat_ofNat_lt (show edgeBufBase + e.1 < 2 ^ w by omega),
              Function.update_self, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6),
              Sum.elim_inl, hmEdge e]
            rfl
          | inr x =>
            rw [hw_r] at hB5
            simp only [s2, execPlain, List.foldl_cons, List.foldl_nil, stepPlain,
              hB3, hB5.1, hB5.2, bv_toNat_ofNat_lt (show vPtr + 1 + 2 * r + 1 < 2 ^ w by omega),
              bv_ofNat_add, bv_toNat_ofNat_lt (show batchBufBase + x.1 < 2 ^ w by omega),
              Function.update_self, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 6),
              Sum.elim_inr, hmBatch x]
            rfl
        exact hstep (wire ⟨r, by omega⟩) rfl
      let mask' := mask + if curBit then 2 ^ r else 0
      have hCondAdd : ∃ kC rC, kC ≤ 2 ∧
          rC 0 = BitVec.ofNat w deg ∧ rC 1 = BitVec.ofNat w mask' ∧ rC 2 = BitVec.ofNat w r ∧
          rC 3 = BitVec.ofNat w (vPtr + 1 + 2 * r + 1) ∧ rC 4 = BitVec.ofNat w (2 ^ r) ∧
          rC 7 = BitVec.ofNat w SBase ∧
          DetExec prog kC s2 { st with pc := pcP + 23, regs := rC } := by
        have hs2c : s2.pc = pcP + 20 ∧ s2.halted = false ∧ s2.mem = st.mem ∧
            s2.regs 0 = BitVec.ofNat w deg ∧ s2.regs 1 = BitVec.ofNat w mask ∧ s2.regs 2 = BitVec.ofNat w r ∧
            s2.regs 3 = BitVec.ofNat w (vPtr + 1 + 2 * r + 1) ∧ s2.regs 4 = BitVec.ofNat w (2 ^ r) ∧
            s2.regs 6 = BitVec.ofNat w 0 ∧ s2.regs 7 = BitVec.ofNat w SBase := by
          refine ⟨by simp [s2, execPlain, stepPlain], by simp [s2, execPlain, stepPlain, hh],
            by simp [s2, execPlain, stepPlain], by simp [s2, execPlain, stepPlain, hB0],
            by simp [s2, execPlain, stepPlain, hB1], by simp [s2, execPlain, stepPlain, hB2],
            by simp [s2, execPlain, stepPlain, hB3], by simp [s2, execPlain, stepPlain, hB4],
            by simp [s2, execPlain, stepPlain], by simp [s2, execPlain, stepPlain, hB7]⟩
        obtain ⟨h2pc, h2h, _, h2r0, h2r1, h2r2, h2r3, h2r4, h2r6, h2r7⟩ := hs2c
        cases hcb : curBit
        · have hge : ¬ (s2.regs 6).toNat < (s2.regs 5).toNat := by simp [h2r6, hs2_bit, hcb, h0nat]
          have dC1 : DetExec prog 1 s2 { s2 with pc := pcP + 21 } := by
            simpa [h2pc, add_assoc] using detExec_branchLt_false h2h (by rw [h2pc]; exact hg20) hge
          have dC2 : DetExec prog 1 { s2 with pc := pcP + 21 } { st with pc := pcP + 23, regs := s2.regs } := by
            have hlt : (s2.regs 6).toNat < (s2.regs 4).toNat := by
              rw [h2r6, h2r4, h0nat, bv_toNat_ofNat_lt (by omega)]; exact Nat.pow_pos (by norm_num)
            have := detExec_branchLt_true (st := { s2 with pc := pcP + 21 }) h2h hg21 hlt
            have hseq : { s2 with pc := pcP + 23 } = { st with pc := pcP + 23, regs := s2.regs } := by
              cases st; simp [s2, execPlain, stepPlain]
            rwa [hseq] at this
          refine ⟨2, s2.regs, by omega, h2r0, by simpa [mask', hcb] using h2r1, h2r2, h2r3, h2r4, h2r7, dC1.trans dC2⟩
        · have hlt : (s2.regs 6).toNat < (s2.regs 5).toNat := by simp [h2r6, hs2_bit, hcb, h0nat, h1nat]
          have dC1 := detExec_branchLt_true h2h (by rw [h2pc]; exact hg20) hlt
          let rC := Function.update s2.regs 1 (BitVec.ofNat w (mask + 2 ^ r))
          have dC2 : DetExec prog 1 { s2 with pc := pcP + 22 } { st with pc := pcP + 23, regs := rC } := by
            have := detExec_plain_one (st := { s2 with pc := pcP + 22 }) h2h hg22 rfl
            have hadd : s2.regs 1 + s2.regs 4 = BitVec.ofNat w (mask + 2 ^ r) := by rw [h2r1, h2r4, bv_ofNat_add]
            have hseq : stepPlain (.add 1 1 4) { s2 with pc := pcP + 22 } = { st with pc := pcP + 23, regs := rC } := by
              dsimp only [stepPlain]
              rw [hadd]
              cases st; simp [rC, s2, execPlain, stepPlain, add_assoc]
            rwa [hseq] at this
          refine ⟨2, rC, by omega, by simp [rC, h2r0], by simp [rC, mask', hcb], by simp [rC, h2r2],
            by simp [rC, h2r3], by simp [rC, h2r4], by simp [rC, h2r7], dC1.trans dC2⟩
      obtain ⟨kC, rC, hkC, hC0, hC1, hC2, hC3, hC4, hC7, dC⟩ := hCondAdd
      have dS3 := detExec_plainSeq [.loadImm 6 1, .add 3 3 6, .add 2 2 6, .add 4 4 4] hgSeq3
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl)
        { st with pc := pcP + 23, regs := rC } rfl hh
      let s3 := execPlain [.loadImm 6 1, .add 3 3 6, .add 2 2 6, .add 4 4 4] { st with pc := pcP + 23, regs := rC }
      have dJ2 := detExec_jmp (by omega) hgJ2 s3 (by simp [s3, execPlain, stepPlain]) (by simp [s3, execPlain, stepPlain, hh])
      let rNext := Function.update (Function.update s3.regs 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)
      have hNextEq : { s3 with pc := pcP, regs := rNext } = { st with pc := pcP, regs := rNext } := by
        cases st; simp [s3, execPlain, stepPlain]
      rw [hNextEq] at dJ2
      have hmask'_lt : mask' < 2 ^ (r + 1) := by
        dsimp only [mask']; rw [pow_succ]; split_ifs <;> omega
      obtain ⟨kRest, regs', hkRest, hR1, hR7, dRest⟩ := ih (r + 1) mask' (by omega) hmask'_lt rNext
        (by simp [rNext, s3, execPlain, stepPlain, hC0])
        (by simp [rNext, s3, execPlain, stepPlain, hC1])
        (by simp [rNext, s3, execPlain, stepPlain, hC2, bv_ofNat_add])
        (by simp [rNext, s3, execPlain, stepPlain, hC3, bv_ofNat_add, show vPtr + 1 + 2 * (r + 1) = vPtr + 1 + 2 * r + 1 + 1 by omega])
        (by simp [rNext, s3, execPlain, stepPlain, hC4, bv_ofNat_add, show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ]; omega])
        (by simp [rNext, s3, execPlain, stepPlain, hC7])
      have hsum_eq : mask' + (∑ k : Fin rem, if Sum.elim edgeA batchA (wire ⟨r + 1 + k.1, by omega⟩) then 2 ^ (r + 1 + k.1) else 0) =
          mask + ∑ k : Fin (rem + 1), if Sum.elim edgeA batchA (wire ⟨r + k.1, by omega⟩) then 2 ^ (r + k.1) else 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ, mask', curBit]
        rw [add_assoc]; congr 2
        refine Finset.sum_congr rfl fun k _ => by
          have : r + (k.1 + 1) = r + 1 + k.1 := by omega
          simp only [this]
      have htot := (((((d1.trans dS1).trans dBase).trans dS2).trans dC).trans dS3).trans dJ2
      refine ⟨1 + 3 + kBase + 4 + kC + 4 + 3 + kRest, regs', by omega, by rwa [hsum_eq] at hR1, hR7, ?_⟩
      exact htot.trans dRest
  obtain ⟨steps, regs', hsteps, hr1', hr7', hd⟩ := hloop deg 0 0 (by omega) (by norm_num) regs hr0 hr1 hr2 hr3 hr4 hr7
  refine ⟨steps, regs', by omega, ?_, hr7', hd⟩
  simpa [bitsToNat] using hr1'

/-- Helper: `Nat.testBit (a + b * 2 ^ d) k = if k < d then Nat.testBit a k else Nat.testBit b (k - d)` for `a < 2 ^ d`. -/
private lemma nat_testBit_add_mul_pow : ∀ (d a b k : ℕ), a < 2 ^ d →
    Nat.testBit (a + b * 2 ^ d) k = if k < d then Nat.testBit a k else Nat.testBit b (k - d) := by
  intro d
  induction d with
  | zero =>
    intro a b k ha
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ d ih =>
    intro a b k ha
    cases k with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_lt_succ, ite_true]
      have : (a + b * 2 ^ (d + 1)) % 2 = a % 2 := by
        rw [pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right]
      simp [this]
    | succ k' =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (a + b * 2 ^ (d + 1)) / 2 = a / 2 + b * 2 ^ d := by
        rw [pow_succ, ← mul_assoc, Nat.add_mul_div_right _ _ (by norm_num)]
      rw [hdiv, ih (a / 2) b k' (by rw [pow_succ] at ha; omega)]
      by_cases hkd : k' < d
      · simp [hkd, show k' + 1 < d + 1 by omega]
      · simp [hkd, show ¬ (k' + 1 < d + 1) by omega, Nat.succ_sub_succ]

/-- Helper: `Nat.testBit (bitsToNat f) r.1 = f r` for any `r : Fin d`. -/
private lemma testBit_bitsToNat {d : ℕ} (f : Fin d → Bool) (r : Fin d) :
    Nat.testBit (bitsToNat f) r.1 = f r := by
  induction d with
  | zero => exact Fin.elim0 r
  | succ d ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hlow : (∑ i : Fin d, if f i.castSucc then 2 ^ (i.castSucc : Fin (d + 1)).1 else 0) < 2 ^ d :=
      bitsToNat_lt (fun i => f i.castSucc)
    have hlast : (if f (Fin.last d) then 2 ^ (Fin.last d : Fin (d + 1)).1 else 0) =
        (if f (Fin.last d) then 1 else 0) * 2 ^ d := by simp [Fin.val_last]
    rw [hlast, nat_testBit_add_mul_pow d _ _ r.1 hlow]
    by_cases hr : r.1 < d
    · rw [if_pos hr]
      exact ih (fun i => f i.castSucc) ⟨r.1, hr⟩
    · rw [if_neg hr]
      have hrd : r.1 = d := by omega
      have hrE : r = Fin.last d := Fin.ext hrd
      rw [hrd, Nat.sub_self, hrE]
      cases f (Fin.last d) <;> simp

/-- Helper: memory encoding of a trivalent `TensorNet (ZMod p) nExt` at `B_base = memBound + B_ptr`. -/
private def netEncodedAt {p w nExt : ℕ} [Fact (Nat.Prime p)] (ℬ : TensorNet (ZMod p) nExt)
    (mem : ℕ → BitVec w) (B_base : ℕ) : Prop :=
  ∀ v : Fin ℬ.numVerts,
    let vp := B_base + 16 * v.1
    mem vp = BitVec.ofNat w (ℬ.deg v) ∧
    (∀ r : Fin (ℬ.deg v),
      match ℬ.wire v r with
      | Sum.inl e => mem (vp + 1 + 2 * r.1) = BitVec.ofNat w 0 ∧ mem (vp + 1 + 2 * r.1 + 1) = BitVec.ofNat w e.1
      | Sum.inr x => mem (vp + 1 + 2 * r.1) = BitVec.ofNat w 1 ∧ mem (vp + 1 + 2 * r.1 + 1) = BitVec.ofNat w x.1) ∧
    (∀ m : Fin 8,
      mem (vp + 7 + m.1) = BitVec.ofNat w (ℬ.table v (fun r => Nat.testBit m.1 r.1)).val)

/-- Part 5b vertex loop (`pc₀ + 16 .. pc₀ + 127`): deterministically multiplies `acc` by
`∏ v : Fin ℬ.numVerts, ℬ.table v (Sum.elim edgeA batchA ∘ ℬ.wire v)` mod `p`. -/
private lemma phase5_vertLoop (p : ℕ) [Fact (Nat.Prime p)] {w nExt : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pc₀ SBase memBound B_ptr batchBufBase edgeBufBase acc : ℕ}
    (ℬ : TensorNet (ZMod p) nExt) (hTri : ℬ.isTrivalent)
    (hAtI : progAt prog (pc₀ + 16) phase5bInitProg)
    (hAtH : progAt prog (pc₀ + 31) (phase5bHeadProg (pc₀ + 31) (pc₀ + 127)))
    (hAtP : progAt prog (pc₀ + 51) (phase5bPortProg (pc₀ + 51)))
    (hAtM : progAt prog (pc₀ + 81) (phase5bMulProg (pc₀ + 31)))
    (hAtA : progAt prog (pc₀ + 108) (phase5bAdvProg (pc₀ + 31)))
    (hp2 : 2 * p < 2 ^ w) (hacc : acc < p)
    (hDisj1 : memBound + 19 ≤ SBase) (hBEnd : memBound + B_ptr + 16 * ℬ.numVerts ≤ SBase)
    (hSBase : SBase + 32 ≤ batchBufBase) (hBB : batchBufBase + nExt ≤ edgeBufBase)
    (hEB : edgeBufBase + ℬ.numIntEdges < 2 ^ w)
    (edgeA : Fin ℬ.numIntEdges → Bool) (batchA : Fin nExt → Bool)
    (st : RAMState w) (hpc : st.pc = pc₀ + 16) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmBB : st.mem (SBase + 6) = BitVec.ofNat w batchBufBase)
    (hmEB : st.mem (SBase + 7) = BitVec.ofNat w edgeBufBase)
    (hmAcc : st.mem (SBase + 8) = BitVec.ofNat w acc)
    (hmP : st.mem (memBound + 11) = BitVec.ofNat w p)
    (hmBV : st.mem (memBound + 13) = BitVec.ofNat w ℬ.numVerts)
    (hmBPtr : st.mem (memBound + 15) = BitVec.ofNat w B_ptr)
    (hmNet : netEncodedAt ℬ st.mem (memBound + B_ptr))
    (hmEdge : ∀ e : Fin ℬ.numIntEdges, st.mem (edgeBufBase + e.1) = if edgeA e then BitVec.ofNat w 1 else 0)
    (hmBatch : ∀ x : Fin nExt, st.mem (batchBufBase + x.1) = if batchA x then BitVec.ofNat w 1 else 0) :
    let prodVal : ZMod p :=
      (acc : ZMod p) * ∏ v : Fin ℬ.numVerts, ℬ.table v (fun r => Sum.elim edgeA batchA (ℬ.wire v r))
    ∃ steps regs', steps ≤ ℬ.numVerts * (6 * p + 150) + 30 ∧
      regs' 7 = BitVec.ofNat w SBase ∧
      DetExec prog steps st
        { st with
          pc := pc₀ + 127
          regs := regs'
          mem := fun a =>
            if a = SBase + 8 then BitVec.ofNat w prodVal.val
            else if a = SBase + 16 then BitVec.ofNat w ℬ.numVerts
            else if a = SBase + 18 then BitVec.ofNat w (memBound + B_ptr + 16 * ℬ.numVerts)
            else st.mem a } := by
  let pcV := pc₀ + 31
  let B_base := memBound + B_ptr
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  -- Step 1: Init `v := 0`, `vPtr := B_base` (`pc₀ + 16 .. pc₀ + 31`, 15 steps)
  have dInit : ∃ rI, rI 7 = BitVec.ofNat w SBase ∧
      DetExec prog 15 st
        { st with
          pc := pcV
          regs := rI
          mem := fun a =>
            if a = SBase + 16 then BitVec.ofNat w 0
            else if a = SBase + 18 then BitVec.ofNat w B_base
            else st.mem a } := by
    have d1 : DetExec prog 1 st { st with pc := pc₀ + 17, regs := Function.update st.regs 0 (BitVec.ofNat w 0) } := by
      have := detExec_plain_one hh (by rw [hpc]; simpa using progAt_getElem? hAtI (i := 0) (by simp [phase5bInitProg]) (.loadImm 0 0) rfl) rfl
      simpa [stepPlain, hpc, add_assoc] using this
    let r1 := Function.update st.regs 0 (BitVec.ofNat w 0)
    have d2 := detExec_storeVar (src := 0) (idx := 16) (SBase := SBase) (by decide)
      (by simpa [add_assoc] using flatSubAt hAtI (off := 1) (storeVar 16 0) (by simp [phase5bInitProg, storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl))
      { st with pc := pc₀ + 17, regs := r1 } rfl hh (by simp [r1, hr7]) (by omega)
    let r2 := Function.update r1 6 (BitVec.ofNat w (SBase + 16))
    let m2 := Function.update st.mem (SBase + 16) (BitVec.ofNat w 0)
    have d3 := detExec_loadVar (dst := 0) (idx := 0) (SBase := SBase) (by decide) (by decide)
      (by simpa [add_assoc] using flatSubAt hAtI (off := 4) (loadVar 0 0) (by simp [phase5bInitProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl))
      { st with pc := pc₀ + 20, regs := r2, mem := m2 } rfl hh (by simp [r2, r1, hr7]) (by omega)
    have hm2_0 : m2 SBase = BitVec.ofNat w memBound := by
      simp [m2, hmB]
    let r3 := Function.update (Function.update r2 6 (BitVec.ofNat w SBase)) 0 (BitVec.ofNat w memBound)
    have d4 := detExec_loadTape (dst := 1) (idx := 15) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
      (by simpa [add_assoc] using flatSubAt hAtI (off := 7) (loadTape 1 15) (by simp [phase5bInitProg, loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl))
      { st with pc := pc₀ + 23, regs := r3, mem := m2 } rfl hh (by simp [r3, r2, r1, hr7]) (by omega)
      (by simpa using hm2_0) (by omega)
    have hm2_15 : m2 (memBound + 15) = BitVec.ofNat w B_ptr := by
      simp [m2, Function.update_of_ne (show memBound + 15 ≠ SBase + 16 by omega), hmBPtr]
    let r4 := Function.update (Function.update r3 6 (BitVec.ofNat w (memBound + 15))) 1 (BitVec.ofNat w B_ptr)
    let r5 := Function.update r4 0 (BitVec.ofNat w B_base)
    have d5 : DetExec prog 1 { st with pc := pc₀ + 27, regs := r4, mem := m2 } { st with pc := pc₀ + 28, regs := r5, mem := m2 } := by
      have hadd : r4 0 + r4 1 = BitVec.ofNat w B_base := by simp [r4, r3, bv_ofNat_add, B_base]
      have := detExec_plain_one (st := { st with pc := pc₀ + 27, regs := r4, mem := m2 }) hh
        (by simpa [add_assoc] using progAt_getElem? hAtI (i := 11) (by simp [phase5bInitProg]) (.add 0 0 1) rfl) rfl
      simpa [stepPlain, hadd, r5, add_assoc] using this
    have d6 := detExec_storeVar (src := 0) (idx := 18) (SBase := SBase) (by decide)
      (by simpa [add_assoc] using flatSubAt hAtI (off := 12) (storeVar 18 0) (by simp [phase5bInitProg, storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl))
      { st with pc := pc₀ + 28, regs := r5, mem := m2 } rfl hh (by simp [r5, r4, r3, r2, r1, hr7]) (by omega)
    let r6 := Function.update r5 6 (BitVec.ofNat w (SBase + 18))
    have hmFin : Function.update m2 (SBase + 18) (r5 0) = fun a =>
        if a = SBase + 16 then BitVec.ofNat w 0 else if a = SBase + 18 then BitVec.ofNat w B_base else st.mem a := by
      funext a; simp only [r5, Function.update_self]
      by_cases h18 : a = SBase + 18
      · subst h18; simp [show SBase + 18 ≠ SBase + 16 by omega]
      · rw [Function.update_of_ne h18]
        by_cases h16 : a = SBase + 16
        · subst h16; simp [m2]
        · simp [m2, h16, h18]
    have htot := ((((d1.trans (by simpa [r2, m2, r1, add_assoc] using d2)).trans
      (by simpa [r3, hm2_0, add_assoc] using d3)).trans
      (by simpa [r4, hm2_15, add_assoc] using d4)).trans d5).trans
      (by simpa [r6, hmFin, pcV, add_assoc] using d6)
    exact ⟨r6, by simp [r6, r5, r4, r3, r2, r1, hr7], htot⟩
  -- Step 2: Sub-block `progAt` extractions (all flat ≤ 27-element lists, instant!)
  have hAtLV16 : progAt prog pcV (loadVar 0 16) :=
    by simpa using flatSubAt hAtH (off := 0) (loadVar 0 16) (by simp [phase5bHeadProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtLT13 : progAt prog (pcV + 3) (loadTape 1 13) :=
    flatSubAt hAtH (off := 3) (loadTape 1 13) (by simp [phase5bHeadProg, loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl)
  have hgBrV : prog[pcV + 7]? = some (.branchLt 0 1 (pcV + 11)) := progAt_getElem? hAtH (by simp [phase5bHeadProg]) _ rfl
  have hAtJExit : progAt prog (pcV + 8) (jmp (pc₀ + 127)) :=
    flatSubAt hAtH (off := 8) (jmp (pc₀ + 127)) (by simp [phase5bHeadProg, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  have hAtLV18a : progAt prog (pcV + 11) (loadVar 3 18) :=
    flatSubAt hAtH (off := 11) (loadVar 3 18) (by simp [phase5bHeadProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  let portInitSeq : RAMProgram := [.loadMem 0 3, .loadImm 1 1, .add 3 3 1, .loadImm 1 0, .loadImm 2 0, .loadImm 4 1]
  have hAtPInit : progAt prog (pcV + 14) portInitSeq :=
    flatSubAt hAtH (off := 14) portInitSeq (by simp [phase5bHeadProg, portInitSeq]) (fun i hi => by simp [portInitSeq] at hi; interval_cases i <;> rfl)
  have hAtM' : progAt prog (pcV + 50) (phase5bMulProg pcV) := by simpa [pcV, add_assoc] using hAtM
  have hAtA' : progAt prog (pcV + 77) (phase5bAdvProg pcV) := by simpa [pcV, add_assoc] using hAtA
  have hAtLV18b : progAt prog (pcV + 50) (loadVar 0 18) :=
    by simpa using flatSubAt hAtM' (off := 0) (loadVar 0 18) (by simp [phase5bMulProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  let loadTvSeq : RAMProgram := [.loadImm 2 7, .add 0 0 2, .add 0 0 1, .loadMem 1 0]
  have hAtLTv : progAt prog (pcV + 53) loadTvSeq :=
    by simpa [add_assoc] using flatSubAt hAtM' (off := 3) loadTvSeq (by simp [phase5bMulProg, loadTvSeq]) (fun i hi => by simp [loadTvSeq] at hi; interval_cases i <;> rfl)
  have hAtLV8 : progAt prog (pcV + 57) (loadVar 0 8) :=
    by simpa [add_assoc] using flatSubAt hAtM' (off := 7) (loadVar 0 8) (by simp [phase5bMulProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtLT11 : progAt prog (pcV + 60) (loadTape 2 11) :=
    by simpa [add_assoc] using flatSubAt hAtM' (off := 10) (loadTape 2 11) (by simp [phase5bMulProg, loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl)
  have hAtMul : progAt prog (pcV + 64) (mulModP (pcV + 64)) := by
    simpa [add_assoc] using flatSubAt hAtM' (off := 14) (mulModP (pcV + 64)) (by simp [phase5bMulProg, mulModP])
      (fun i hi => by simp [mulModP] at hi; interval_cases i <;> simp [phase5bMulProg, mulModP, add_assoc])
  have hAtSV8 : progAt prog (pcV + 74) (storeVar 8 3) :=
    by simpa [add_assoc] using flatSubAt hAtM' (off := 24) (storeVar 8 3) (by simp [phase5bMulProg, storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl)
  have hAtLV18c : progAt prog (pcV + 77) (loadVar 0 18) :=
    by simpa using flatSubAt hAtA' (off := 0) (loadVar 0 18) (by simp [phase5bAdvProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtAdvP : progAt prog (pcV + 80) [.loadImm 1 16, .add 0 0 1] :=
    by simpa [add_assoc] using flatSubAt hAtA' (off := 3) [.loadImm 1 16, .add 0 0 1] (by simp [phase5bAdvProg]) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hAtSV18 : progAt prog (pcV + 82) (storeVar 18 0) :=
    by simpa [add_assoc] using flatSubAt hAtA' (off := 5) (storeVar 18 0) (by simp [phase5bAdvProg, storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl)
  have hAtLV16b : progAt prog (pcV + 85) (loadVar 0 16) :=
    by simpa [add_assoc] using flatSubAt hAtA' (off := 8) (loadVar 0 16) (by simp [phase5bAdvProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtAdvV : progAt prog (pcV + 88) [.loadImm 1 1, .add 0 0 1] :=
    by simpa [add_assoc] using flatSubAt hAtA' (off := 11) [.loadImm 1 1, .add 0 0 1] (by simp [phase5bAdvProg]) (fun i hi => by simp at hi; interval_cases i <;> rfl)
  have hAtSV16 : progAt prog (pcV + 90) (storeVar 16 0) :=
    by simpa [add_assoc] using flatSubAt hAtA' (off := 13) (storeVar 16 0) (by simp [phase5bAdvProg, storeVar]) (fun i hi => by simp [storeVar] at hi; interval_cases i <;> rfl)
  have hAtJLoop : progAt prog (pcV + 93) (jmp pcV) :=
    by simpa [add_assoc] using flatSubAt hAtA' (off := 16) (jmp pcV) (by simp [phase5bAdvProg, jmp]) (fun i hi => by simp [jmp] at hi; interval_cases i <;> rfl)
  have hloop : ∀ (rem v : ℕ) (hv : v + rem = ℬ.numVerts) (curAcc : ZMod p) (regs : Fin 8 → BitVec w),
      regs 7 = BitVec.ofNat w SBase →
      let mCur : ℕ → BitVec w := fun a =>
        if a = SBase + 8 then BitVec.ofNat w curAcc.val
        else if a = SBase + 16 then BitVec.ofNat w v
        else if a = SBase + 18 then BitVec.ofNat w (B_base + 16 * v)
        else st.mem a
      let finVal : ZMod p :=
        curAcc * ∏ k : Fin rem, ℬ.table ⟨v + k.1, by omega⟩ (fun r => Sum.elim edgeA batchA (ℬ.wire ⟨v + k.1, by omega⟩ r))
      ∃ steps regs', steps ≤ rem * (6 * p + 150) + 11 ∧
        regs' 7 = BitVec.ofNat w SBase ∧
        DetExec prog steps { st with pc := pcV, regs := regs, mem := mCur }
          { st with
            pc := pc₀ + 127
            regs := regs'
            mem := fun a =>
              if a = SBase + 8 then BitVec.ofNat w finVal.val
              else if a = SBase + 16 then BitVec.ofNat w ℬ.numVerts
              else if a = SBase + 18 then BitVec.ofNat w (B_base + 16 * ℬ.numVerts)
              else st.mem a } := by
    intro rem
    induction rem with
    | zero =>
      intro v hv curAcc regs hr7'
      dsimp only
      have hvE : v = ℬ.numVerts := by omega
      let mCur : ℕ → BitVec w := fun a =>
        if a = SBase + 8 then BitVec.ofNat w curAcc.val
        else if a = SBase + 16 then BitVec.ofNat w v
        else if a = SBase + 18 then BitVec.ofNat w (B_base + 16 * v)
        else st.mem a
      have d1 := detExec_loadVar (dst := 0) (idx := 16) (SBase := SBase) (by decide) (by decide)
        hAtLV16 { st with pc := pcV, regs := regs, mem := mCur } rfl hh hr7' (by omega)
      have hm16 : mCur (SBase + 16) = BitVec.ofNat w v := by simp [mCur, show SBase + 16 ≠ SBase + 8 by omega]
      let r1 := Function.update (Function.update regs 6 (BitVec.ofNat w (SBase + 16))) 0 (BitVec.ofNat w v)
      have d2 := detExec_loadTape (dst := 1) (idx := 13) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
        hAtLT13 { st with pc := pcV + 3, regs := r1, mem := mCur } rfl hh (by simp [r1, hr7']) (by omega)
        (by simp [mCur, show SBase ≠ SBase + 8 by omega, show SBase ≠ SBase + 16 by omega, show SBase ≠ SBase + 18 by omega, hmB])
        (by omega)
      have hm13 : mCur (memBound + 13) = BitVec.ofNat w ℬ.numVerts := by
        dsimp only [mCur]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hmBV
      let r2 := Function.update (Function.update r1 6 (BitVec.ofNat w (memBound + 13))) 1 (BitVec.ofNat w ℬ.numVerts)
      have d3 : DetExec prog 1 { st with pc := pcV + 7, regs := r2, mem := mCur } { st with pc := pcV + 8, regs := r2, mem := mCur } := by
        have hge : ¬ (r2 0).toNat < (r2 1).toNat := by simp [r2, r1, hvE]
        simpa [add_assoc] using detExec_branchLt_false (st := { st with pc := pcV + 7, regs := r2, mem := mCur }) hh hgBrV hge
      have d4 := detExec_jmp (by omega) hAtJExit { st with pc := pcV + 8, regs := r2, mem := mCur } rfl hh
      have hfinEq : curAcc * ∏ k : Fin 0, ℬ.table ⟨v + k.1, by omega⟩ (fun r => Sum.elim edgeA batchA (ℬ.wire ⟨v + k.1, by omega⟩ r)) = curAcc := by simp
      have hmEq : mCur = fun a =>
          if a = SBase + 8 then BitVec.ofNat w (curAcc * ∏ k : Fin 0, ℬ.table ⟨v + k.1, by omega⟩ (fun r => Sum.elim edgeA batchA (ℬ.wire ⟨v + k.1, by omega⟩ r))).val
          else if a = SBase + 16 then BitVec.ofNat w ℬ.numVerts
          else if a = SBase + 18 then BitVec.ofNat w (B_base + 16 * ℬ.numVerts)
          else st.mem a := by
        funext a; dsimp only [mCur]; rw [hfinEq, hvE]
      refine ⟨11, Function.update (Function.update r2 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1),
        by omega, by simp [r2, r1, hr7'], ?_⟩
      have hd1 : DetExec prog 3 { st with pc := pcV, regs := regs, mem := mCur } { st with pc := pcV + 3, regs := r1, mem := mCur } := by
        simpa [r1, hm16] using d1
      have hd2 : DetExec prog 4 { st with pc := pcV + 3, regs := r1, mem := mCur } { st with pc := pcV + 7, regs := r2, mem := mCur } := by
        simpa [r2, hm13, add_assoc] using d2
      have htot := ((hd1.trans hd2).trans d3).trans d4
      simpa [hvE, hmEq] using htot
    | succ rem ih =>
      intro v hv curAcc regs hr7'
      dsimp only
      let mCur : ℕ → BitVec w := fun a =>
        if a = SBase + 8 then BitVec.ofNat w curAcc.val
        else if a = SBase + 16 then BitVec.ofNat w v
        else if a = SBase + 18 then BitVec.ofNat w (B_base + 16 * v)
        else st.mem a
      have hm_unch : ∀ a, a ≠ SBase + 8 → a ≠ SBase + 16 → a ≠ SBase + 18 → mCur a = st.mem a := fun a h8 h16 h18 => by
        simp [mCur, h8, h16, h18]
      have d1 := detExec_loadVar (dst := 0) (idx := 16) (SBase := SBase) (by decide) (by decide)
        hAtLV16 { st with pc := pcV, regs := regs, mem := mCur } rfl hh hr7' (by omega)
      have hm16 : mCur (SBase + 16) = BitVec.ofNat w v := by simp [mCur, show SBase + 16 ≠ SBase + 8 by omega]
      let r1 := Function.update (Function.update regs 6 (BitVec.ofNat w (SBase + 16))) 0 (BitVec.ofNat w v)
      have d2 := detExec_loadTape (dst := 1) (idx := 13) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
        hAtLT13 { st with pc := pcV + 3, regs := r1, mem := mCur } rfl hh (by simp [r1, hr7']) (by omega)
        (by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmB) (by omega)
      have hm13 : mCur (memBound + 13) = BitVec.ofNat w ℬ.numVerts := by
        rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmBV
      let r2 := Function.update (Function.update r1 6 (BitVec.ofNat w (memBound + 13))) 1 (BitVec.ofNat w ℬ.numVerts)
      have d3 : DetExec prog 1 { st with pc := pcV + 7, regs := r2, mem := mCur } { st with pc := pcV + 11, regs := r2, mem := mCur } := by
        have hlt : (r2 0).toNat < (r2 1).toNat := by
          simp only [r2, r1, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1),
            Function.update_of_ne (by decide : (0 : Fin 8) ≠ 6),
            bv_toNat_ofNat_lt (show v < 2 ^ w by omega), bv_toNat_ofNat_lt (show ℬ.numVerts < 2 ^ w by omega)]
          omega
        exact detExec_branchLt_true (st := { st with pc := pcV + 7, regs := r2, mem := mCur }) hh hgBrV hlt
      have d4 := detExec_loadVar (dst := 3) (idx := 18) (SBase := SBase) (by decide) (by decide)
        hAtLV18a { st with pc := pcV + 11, regs := r2, mem := mCur } rfl hh (by simp [r2, r1, hr7']) (by omega)
      have hm18 : mCur (SBase + 18) = BitVec.ofNat w (B_base + 16 * v) := by
        simp [mCur, show SBase + 18 ≠ SBase + 8 by omega, show SBase + 18 ≠ SBase + 16 by omega]
      let r3 := Function.update (Function.update r2 6 (BitVec.ofNat w (SBase + 18))) 3 (BitVec.ofNat w (B_base + 16 * v))
      have d5 := detExec_plainSeq portInitSeq hAtPInit
        (by intro i hi; simp [portInitSeq] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        { st with pc := pcV + 14, regs := r3, mem := mCur } rfl hh
      let sPI := execPlain portInitSeq { st with pc := pcV + 14, regs := r3, mem := mCur }
      let vf : Fin ℬ.numVerts := ⟨v, by omega⟩
      have hNetV := hmNet vf
      have hvDeg : mCur (B_base + 16 * v) = BitVec.ofNat w (ℬ.deg vf) := by
        rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hNetV.1
      obtain ⟨kP, rP, hkP, hrP1, hrP7, dPort⟩ := phase5_portLoop
        (SBase := SBase) (batchBufBase := batchBufBase) (edgeBufBase := edgeBufBase) (vPtr := B_base + 16 * v)
        hw hAtP (by omega) (by omega) (by omega) (by omega)
        (by omega) (ℬ.deg vf) (hTri vf) (ℬ.wire vf) edgeA batchA
        { st with mem := mCur } hh
        (by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmBB)
        (by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmEB)
        (fun e => by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmEdge e)
        (fun x => by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmBatch x)
        (fun r => by
          have hrp := hNetV.2.1 r
          have hdeg3 : ℬ.deg vf ≤ 3 := hTri vf
          cases hwr : ℬ.wire vf r with
          | inl e =>
            rw [hwr] at hrp
            exact ⟨by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hrp.1,
              by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hrp.2⟩
          | inr x =>
            rw [hwr] at hrp
            exact ⟨by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hrp.1,
              by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hrp.2⟩)
        sPI.regs
        (by simp [sPI, portInitSeq, execPlain, stepPlain, r3, bv_toNat_ofNat_lt (show B_base + 16 * v < 2 ^ w by omega), hvDeg])
        (by simp [sPI, portInitSeq, execPlain, stepPlain])
        (by simp [sPI, portInitSeq, execPlain, stepPlain])
        (by simp [sPI, portInitSeq, execPlain, stepPlain, r3, bv_ofNat_add])
        (by simp [sPI, portInitSeq, execPlain, stepPlain])
        (by simp [sPI, portInitSeq, execPlain, stepPlain, r3, r2, r1, hr7'])
      have hsPI_eq : execPlain portInitSeq { st with pc := pcV + 14, regs := r3, mem := mCur } =
          { st with pc := pc₀ + 51, regs := sPI.regs, mem := mCur } := by
        cases st; simp [sPI, portInitSeq, execPlain, stepPlain, pcV]
      rw [hsPI_eq] at d5
      let maskV : ℕ := bitsToNat fun r : Fin (ℬ.deg vf) => Sum.elim edgeA batchA (ℬ.wire vf r)
      have hmaskV_lt : maskV < 8 := by
        have h1 := bitsToNat_lt (fun r : Fin (ℬ.deg vf) => Sum.elim edgeA batchA (ℬ.wire vf r))
        have h2 : 2 ^ ℬ.deg vf ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (hTri vf)
        omega
      let tvZ : ZMod p := ℬ.table vf (fun r => Sum.elim edgeA batchA (ℬ.wire vf r))
      have htv_eq : mCur (B_base + 16 * v + 7 + maskV) = BitVec.ofNat w tvZ.val := by
        rw [hm_unch _ (by omega) (by omega) (by omega), hNetV.2.2 ⟨maskV, hmaskV_lt⟩]
        exact congrArg (fun z : ZMod p => BitVec.ofNat w z.val)
          (congrArg (ℬ.table vf) (funext fun r => testBit_bitsToNat _ r))
      have d6 := detExec_loadVar (dst := 0) (idx := 18) (SBase := SBase) (by decide) (by decide)
        hAtLV18b { st with pc := pcV + 50, regs := rP, mem := mCur } rfl hh hrP7 (by omega)
      let r6 := Function.update (Function.update rP 6 (BitVec.ofNat w (SBase + 18))) 0 (BitVec.ofNat w (B_base + 16 * v))
      have d7 := detExec_plainSeq loadTvSeq hAtLTv
        (by intro i hi; simp [loadTvSeq] at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl)
        { st with pc := pcV + 53, regs := r6, mem := mCur } rfl hh
      let s7 := execPlain loadTvSeq { st with pc := pcV + 53, regs := r6, mem := mCur }
      have hs7_r1 : s7.regs 1 = BitVec.ofNat w tvZ.val := by
        have haddr : s7.regs 1 = mCur (B_base + 16 * v + 7 + maskV) := by
          simp only [s7, loadTvSeq, execPlain, List.foldl_cons, List.foldl_nil, stepPlain, r6,
            Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0),
            Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 8) ≠ 6),
            hrP1, bv_ofNat_add]
          exact congrArg mCur (bv_toNat_ofNat_lt (show B_base + 16 * v + 7 + maskV < 2 ^ w by omega))
        rw [haddr, htv_eq]
      have hr6_7 : r6 7 = BitVec.ofNat w SBase := by simp [r6, hrP7]
      have hs7_7 : s7.regs 7 = BitVec.ofNat w SBase := by simp [s7, loadTvSeq, execPlain, stepPlain, hr6_7]
      have d8 := detExec_loadVar (dst := 0) (idx := 8) (SBase := SBase) (by decide) (by decide)
        hAtLV8 { st with pc := pcV + 57, regs := s7.regs, mem := mCur } rfl hh hs7_7 (by omega)
      have hm8 : mCur (SBase + 8) = BitVec.ofNat w curAcc.val := by simp [mCur]
      let r8 := Function.update (Function.update s7.regs 6 (BitVec.ofNat w (SBase + 8))) 0 (BitVec.ofNat w curAcc.val)
      have hr8_7 : r8 7 = BitVec.ofNat w SBase := by simp [r8, hs7_7]
      have d9 := detExec_loadTape (dst := 2) (idx := 11) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
        hAtLT11 { st with pc := pcV + 60, regs := r8, mem := mCur } rfl hh hr8_7 (by omega)
        (by dsimp only; rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmB) (by omega)
      have hm11 : mCur (memBound + 11) = BitVec.ofNat w p := by rw [hm_unch _ (by omega) (by omega) (by omega)]; exact hmP
      let r9 := Function.update (Function.update r8 6 (BitVec.ofNat w (memBound + 11))) 2 (BitVec.ofNat w p)
      have hr9_7 : r9 7 = BitVec.ofNat w SBase := by simp [r9, hr8_7]
      obtain ⟨kM, rM, hkM, hrM3, _, hrM7, dMul⟩ := detExec_mulModP (by omega) (p := p) (a := curAcc.val) (b := tvZ.val)
        hAtMul hp2 curAcc.val_lt tvZ.val_lt { st with pc := pcV + 64, regs := r9, mem := mCur } rfl hh
        (by simp [r9, r8]) (by simp [r9, r8, hs7_r1]) (by simp [r9])
      have hmulVal : (curAcc.val * tvZ.val) % p = (curAcc * tvZ).val := by rw [ZMod.val_mul]
      rw [hmulVal] at hrM3
      have hrM_7 : rM 7 = BitVec.ofNat w SBase := hrM7.trans hr9_7
      have d10 := detExec_storeVar (src := 3) (idx := 8) (SBase := SBase) (by decide)
        hAtSV8 { st with pc := pcV + 74, regs := rM, mem := mCur } rfl hh hrM_7 (by omega)
      let r10 := Function.update rM 6 (BitVec.ofNat w (SBase + 8))
      have hr10_7 : r10 7 = BitVec.ofNat w SBase := by simp [r10, hrM_7]
      let m10 := Function.update mCur (SBase + 8) (BitVec.ofNat w (curAcc * tvZ).val)
      have d11 := detExec_loadVar (dst := 0) (idx := 18) (SBase := SBase) (by decide) (by decide)
        hAtLV18c { st with pc := pcV + 77, regs := r10, mem := m10 } rfl hh hr10_7 (by omega)
      have hm10_18 : m10 (SBase + 18) = BitVec.ofNat w (B_base + 16 * v) := by
        simp [m10, hm18]
      let r11 := Function.update (Function.update r10 6 (BitVec.ofNat w (SBase + 18))) 0 (BitVec.ofNat w (B_base + 16 * v))
      have hr11_7 : r11 7 = BitVec.ofNat w SBase := by simp [r11, hr10_7]
      have d12 := detExec_plainSeq [.loadImm 1 16, .add 0 0 1] hAtAdvP
        (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
        { st with pc := pcV + 80, regs := r11, mem := m10 } rfl hh
      let s12 := execPlain [.loadImm 1 16, .add 0 0 1] { st with pc := pcV + 80, regs := r11, mem := m10 }
      have hs12_7 : s12.regs 7 = BitVec.ofNat w SBase := by simp [s12, execPlain, stepPlain, hr11_7]
      have d13 := detExec_storeVar (src := 0) (idx := 18) (SBase := SBase) (by decide)
        hAtSV18 { st with pc := pcV + 82, regs := s12.regs, mem := m10 } rfl hh hs12_7 (by omega)
      have hs12_r0 : s12.regs 0 = BitVec.ofNat w (B_base + 16 * (v + 1)) := by
        simp [s12, execPlain, stepPlain, r11, bv_ofNat_add, show B_base + 16 * (v + 1) = B_base + 16 * v + 16 by ring]
      let r13 := Function.update s12.regs 6 (BitVec.ofNat w (SBase + 18))
      have hr13_7 : r13 7 = BitVec.ofNat w SBase := by simp [r13, hs12_7]
      let m13 := Function.update m10 (SBase + 18) (BitVec.ofNat w (B_base + 16 * (v + 1)))
      have d14 := detExec_loadVar (dst := 0) (idx := 16) (SBase := SBase) (by decide) (by decide)
        hAtLV16b { st with pc := pcV + 85, regs := r13, mem := m13 } rfl hh hr13_7 (by omega)
      have hm13_16 : m13 (SBase + 16) = BitVec.ofNat w v := by
        simp [m13, m10, hm16]
      let r14 := Function.update (Function.update r13 6 (BitVec.ofNat w (SBase + 16))) 0 (BitVec.ofNat w v)
      have hr14_7 : r14 7 = BitVec.ofNat w SBase := by simp [r14, hr13_7]
      have d15 := detExec_plainSeq [.loadImm 1 1, .add 0 0 1] hAtAdvV
        (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
        { st with pc := pcV + 88, regs := r14, mem := m13 } rfl hh
      let s15 := execPlain [.loadImm 1 1, .add 0 0 1] { st with pc := pcV + 88, regs := r14, mem := m13 }
      have hs15_7 : s15.regs 7 = BitVec.ofNat w SBase := by simp [s15, execPlain, stepPlain, hr14_7]
      have d16 := detExec_storeVar (src := 0) (idx := 16) (SBase := SBase) (by decide)
        hAtSV16 { st with pc := pcV + 90, regs := s15.regs, mem := m13 } rfl hh hs15_7 (by omega)
      have hs15_r0 : s15.regs 0 = BitVec.ofNat w (v + 1) := by simp [s15, execPlain, stepPlain, r14, bv_ofNat_add]
      let r16 := Function.update s15.regs 6 (BitVec.ofNat w (SBase + 16))
      let m16 : ℕ → BitVec w := fun a =>
        if a = SBase + 8 then BitVec.ofNat w (curAcc * tvZ).val
        else if a = SBase + 16 then BitVec.ofNat w (v + 1)
        else if a = SBase + 18 then BitVec.ofNat w (B_base + 16 * (v + 1))
        else st.mem a
      have hm16_eq : Function.update m13 (SBase + 16) (BitVec.ofNat w (v + 1)) = m16 := by
        funext a; dsimp only [m16, m13, m10, mCur]
        by_cases h16 : a = SBase + 16
        · subst h16; simp
        · rw [Function.update_of_ne h16]
          by_cases h18 : a = SBase + 18
          · subst h18; simp
          · rw [Function.update_of_ne h18]
            by_cases h8 : a = SBase + 8
            · subst h8; simp
            · simp [h8, h16, h18]
      have d17 := detExec_jmp (by omega) hAtJLoop { st with pc := pcV + 93, regs := r16, mem := m16 } rfl hh
      let rNext := Function.update (Function.update r16 5 (BitVec.ofNat w 0)) 6 (BitVec.ofNat w 1)
      have hrNext7 : rNext 7 = BitVec.ofNat w SBase := by simp [rNext, r16, hs15_7]
      obtain ⟨kRest, regs', hkRest, hr7Fin, dRest⟩ := ih (v + 1) (by omega) (curAcc * tvZ) rNext hrNext7
      have htabCongr : ∀ u₁ u₂ : Fin ℬ.numVerts, u₁ = u₂ →
          ℬ.table u₁ (fun r => Sum.elim edgeA batchA (ℬ.wire u₁ r)) =
          ℬ.table u₂ (fun r => Sum.elim edgeA batchA (ℬ.wire u₂ r)) := fun u₁ u₂ h => by subst h; rfl
      have hprod_eq : (curAcc * tvZ) * ∏ k : Fin rem, ℬ.table ⟨v + 1 + k.1, by omega⟩ (fun r => Sum.elim edgeA batchA (ℬ.wire ⟨v + 1 + k.1, by omega⟩ r)) =
          curAcc * ∏ k : Fin (rem + 1), ℬ.table ⟨v + k.1, by omega⟩ (fun r => Sum.elim edgeA batchA (ℬ.wire ⟨v + k.1, by omega⟩ r)) := by
        rw [Fin.prod_univ_succ, ← mul_assoc]
        exact congrArg ((curAcc * tvZ) * ·)
          (Finset.prod_congr rfl fun k _ => htabCongr _ _ (Fin.ext (by simp [Fin.val_succ]; omega)))
      have dOne : DetExec prog (3 + 4 + 1 + 3 + 6 + kP + 3 + 4 + 3 + 4 + kM + 3 + 3 + 2 + 3 + 3 + 2 + 3 + 3)
          { st with pc := pcV, regs := regs, mem := mCur } { st with pc := pcV, regs := rNext, mem := m16 } := by
        have h1 : DetExec prog 3 { st with pc := pcV, regs := regs, mem := mCur } { st with pc := pcV + 3, regs := r1, mem := mCur } := by
          simpa [r1, hm16] using d1
        have h2 : DetExec prog 4 { st with pc := pcV + 3, regs := r1, mem := mCur } { st with pc := pcV + 7, regs := r2, mem := mCur } := by
          simpa [r2, hm13, add_assoc] using d2
        have h4 : DetExec prog 3 { st with pc := pcV + 11, regs := r2, mem := mCur } { st with pc := pcV + 14, regs := r3, mem := mCur } := by
          simpa [r3, hm18, add_assoc] using d4
        have h5 : DetExec prog 6 { st with pc := pcV + 14, regs := r3, mem := mCur } { st with pc := pcV + 20, regs := sPI.regs, mem := mCur } := by
          simpa [portInitSeq, pcV, add_assoc] using d5
        have hP : DetExec prog kP { st with pc := pcV + 20, regs := sPI.regs, mem := mCur } { st with pc := pcV + 50, regs := rP, mem := mCur } := by
          simpa [pcV, add_assoc] using dPort
        have h6 : DetExec prog 3 { st with pc := pcV + 50, regs := rP, mem := mCur } { st with pc := pcV + 53, regs := r6, mem := mCur } := by
          simpa [r6, hm18, add_assoc] using d6
        have h7 : DetExec prog 4 { st with pc := pcV + 53, regs := r6, mem := mCur } { st with pc := pcV + 57, regs := s7.regs, mem := mCur } := by
          have hs7eq : execPlain loadTvSeq { st with pc := pcV + 53, regs := r6, mem := mCur } =
              { st with pc := pcV + 57, regs := s7.regs, mem := mCur } := by
            cases st; simp [s7, loadTvSeq, execPlain, stepPlain]
          simpa [loadTvSeq, hs7eq] using d7
        have h8 : DetExec prog 3 { st with pc := pcV + 57, regs := s7.regs, mem := mCur } { st with pc := pcV + 60, regs := r8, mem := mCur } := by
          simpa [r8, hm8, add_assoc] using d8
        have h9 : DetExec prog 4 { st with pc := pcV + 60, regs := r8, mem := mCur } { st with pc := pcV + 64, regs := r9, mem := mCur } := by
          simpa [r9, hm11, add_assoc] using d9
        have h10 : DetExec prog 3 { st with pc := pcV + 74, regs := rM, mem := mCur } { st with pc := pcV + 77, regs := r10, mem := m10 } := by
          simpa [r10, m10, hrM3, add_assoc] using d10
        have h11 : DetExec prog 3 { st with pc := pcV + 77, regs := r10, mem := m10 } { st with pc := pcV + 80, regs := r11, mem := m10 } := by
          simpa [r11, hm10_18, add_assoc] using d11
        have h12 : DetExec prog 2 { st with pc := pcV + 80, regs := r11, mem := m10 } { st with pc := pcV + 82, regs := s12.regs, mem := m10 } := by
          have hs12eq : execPlain [.loadImm 1 16, .add 0 0 1] { st with pc := pcV + 80, regs := r11, mem := m10 } =
              { st with pc := pcV + 82, regs := s12.regs, mem := m10 } := by
            cases st; simp [s12, execPlain, stepPlain]
          simpa [hs12eq] using d12
        have h13 : DetExec prog 3 { st with pc := pcV + 82, regs := s12.regs, mem := m10 } { st with pc := pcV + 85, regs := r13, mem := m13 } := by
          simpa [r13, m13, hs12_r0, add_assoc] using d13
        have h14 : DetExec prog 3 { st with pc := pcV + 85, regs := r13, mem := m13 } { st with pc := pcV + 88, regs := r14, mem := m13 } := by
          simpa [r14, hm13_16, add_assoc] using d14
        have h15 : DetExec prog 2 { st with pc := pcV + 88, regs := r14, mem := m13 } { st with pc := pcV + 90, regs := s15.regs, mem := m13 } := by
          have hs15eq : execPlain [.loadImm 1 1, .add 0 0 1] { st with pc := pcV + 88, regs := r14, mem := m13 } =
              { st with pc := pcV + 90, regs := s15.regs, mem := m13 } := by
            cases st; simp [s15, execPlain, stepPlain]
          simpa [hs15eq] using d15
        have h16 : DetExec prog 3 { st with pc := pcV + 90, regs := s15.regs, mem := m13 } { st with pc := pcV + 93, regs := r16, mem := m16 } := by
          simpa [r16, hm16_eq, hs15_r0, add_assoc] using d16
        have h17 : DetExec prog 3 { st with pc := pcV + 93, regs := r16, mem := m16 } { st with pc := pcV, regs := rNext, mem := m16 } := by
          simpa [rNext] using d17
        exact (((((((((((((((((h1.trans h2).trans d3).trans h4).trans h5).trans hP).trans h6).trans h7).trans h8).trans h9).trans dMul).trans h10).trans h11).trans h12).trans h13).trans h14).trans h15).trans h16).trans h17
      refine ⟨(3 + 4 + 1 + 3 + 6 + kP + 3 + 4 + 3 + 4 + kM + 3 + 3 + 2 + 3 + 3 + 2 + 3 + 3) + kRest, regs', ?_, hr7Fin, ?_⟩
      · have htv_lt : tvZ.val < p := tvZ.val_lt
        have : (rem + 1) * (6 * p + 150) = rem * (6 * p + 150) + (6 * p + 150) := by ring
        omega
      · simpa [hprod_eq] using dOne.trans dRest
  obtain ⟨rI, hrI7, dI⟩ := dInit
  have haccVal : ((acc : ZMod p)).val = acc := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hacc]
  have hmInitEq : (fun a => if a = SBase + 16 then BitVec.ofNat w 0 else if a = SBase + 18 then BitVec.ofNat w B_base else st.mem a) =
      fun a => if a = SBase + 8 then BitVec.ofNat w ((acc : ZMod p)).val
        else if a = SBase + 16 then BitVec.ofNat w 0
        else if a = SBase + 18 then BitVec.ofNat w (B_base + 16 * 0) else st.mem a := by
    funext a
    by_cases h8 : a = SBase + 8
    · subst h8; simp [show SBase + 8 ≠ SBase + 16 by omega, show SBase + 8 ≠ SBase + 18 by omega, hmAcc, haccVal]
    · simp [h8]
  rw [hmInitEq] at dI
  obtain ⟨kL, regs', hkL, hr7', dL⟩ := hloop ℬ.numVerts 0 (by omega) (acc : ZMod p) rI hrI7
  have hfinEq : ((acc : ZMod p) * ∏ k : Fin ℬ.numVerts, ℬ.table ⟨0 + k.1, by omega⟩ (fun r => Sum.elim edgeA batchA (ℬ.wire ⟨0 + k.1, by omega⟩ r))) =
      (acc : ZMod p) * ∏ v : Fin ℬ.numVerts, ℬ.table v (fun r => Sum.elim edgeA batchA (ℬ.wire v r)) := by
    have htc : ∀ u₁ u₂ : Fin ℬ.numVerts, u₁ = u₂ →
        ℬ.table u₁ (fun r => Sum.elim edgeA batchA (ℬ.wire u₁ r)) =
        ℬ.table u₂ (fun r => Sum.elim edgeA batchA (ℬ.wire u₂ r)) := fun u₁ u₂ h => by subst h; rfl
    congr 1; refine Finset.prod_congr rfl fun v _ => htc _ _ (Fin.ext (Nat.zero_add v.1))
  refine ⟨15 + kL, regs', by omega, hr7', ?_⟩
  simpa [hfinEq] using dI.trans dL

/-- Full Phase 5 specification: evaluates `ℬ.eval batchA`, multiplies into `acc`, zeroes `batchBuf`,
and dispatches to `afterMidFlushPc` (if `isFinal = 0`) or `pc₀ + 147` (if `isFinal = 1`). -/
private lemma phase5_spec (p : ℕ) [Fact (Nat.Prime p)] {w nExt : ℕ} (hw : 4 ≤ w)
    {prog : RAMProgram} {pc₀ afterMidFlushPc SBase memBound B_ptr batchBufBase edgeBufBase acc isFinal : ℕ}
    (ℬ : TensorNet (ZMod p) nExt) (hTri : ℬ.isTrivalent)
    (hAt : progAt prog pc₀ (phase5Prog pc₀ afterMidFlushPc))
    (hp2 : 2 * p < 2 ^ w) (hacc : acc < p) (hisF : isFinal ≤ 1)
    (hDisj1 : memBound + 19 ≤ SBase) (hBEnd : memBound + B_ptr + 16 * ℬ.numVerts ≤ SBase)
    (hSBase : SBase + 32 ≤ batchBufBase) (hBB : batchBufBase + nExt ≤ edgeBufBase)
    (hEB : edgeBufBase + ℬ.numIntEdges < 2 ^ w)
    (batchA : Fin nExt → Bool)
    (st : RAMState w) (hpc : st.pc = pc₀) (hh : st.halted = false)
    (hr7 : st.regs 7 = BitVec.ofNat w SBase)
    (hmB : st.mem SBase = BitVec.ofNat w memBound)
    (hmBB : st.mem (SBase + 6) = BitVec.ofNat w batchBufBase)
    (hmEB : st.mem (SBase + 7) = BitVec.ofNat w edgeBufBase)
    (hmAcc : st.mem (SBase + 8) = BitVec.ofNat w acc)
    (hmIsF : st.mem (SBase + 19) = BitVec.ofNat w isFinal)
    (hmP : st.mem (memBound + 11) = BitVec.ofNat w p)
    (hmBV : st.mem (memBound + 13) = BitVec.ofNat w ℬ.numVerts)
    (hmBE : st.mem (memBound + 14) = BitVec.ofNat w ℬ.numIntEdges)
    (hmBPtr : st.mem (memBound + 15) = BitVec.ofNat w B_ptr)
    (hmNExt : st.mem (memBound + 17) = BitVec.ofNat w nExt)
    (hmNet : netEncodedAt ℬ st.mem (memBound + B_ptr))
    (hmBatch : ∀ x : Fin nExt, st.mem (batchBufBase + x.1) = if batchA x then BitVec.ofNat w 1 else 0)
    (remFuel : ℕ) (factor : ZMod p)
    (hCont : ∀ (acc' : ℕ) (hacc' : acc' < p) (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase →
      mem' (SBase + 8) = BitVec.ofNat w acc' →
      (∀ x : Fin nExt, mem' (batchBufBase + x.1) = 0) →
      (∀ a, a ≠ SBase + 8 → a ≠ SBase + 16 → a ≠ SBase + 18 →
        ¬ (batchBufBase ≤ a ∧ a < batchBufBase + nExt) →
        ¬ (edgeBufBase ≤ a ∧ a < edgeBufBase + ℬ.numIntEdges) → mem' a = st.mem a) →
      let targetPc := if isFinal = 0 then afterMidFlushPc else pc₀ + 147
      let stC : RAMState w := { st with pc := targetPc, regs := regs, mem := mem' }
      haltsWithin prog remFuel stC ∧ evalCount p prog remFuel stC = (acc' : ZMod p) * factor)
    (fuel : ℕ) (hfuel : 6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * nExt + 65 + remFuel ≤ fuel) :
    haltsWithin prog fuel st ∧
    evalCount p prog fuel st = (acc : ZMod p) * ℬ.eval batchA * factor := by
  obtain ⟨hAt5a, hAt5bI, hAt5bH, hAt5bP, hAt5bM, hAt5bA, hAt5c⟩ := phase5_split hAt
  let pcAfterV := pc₀ + 127
  have hAt5c' : progAt prog pcAfterV (phase5cProg pcAfterV afterMidFlushPc) := by
    simpa [pcAfterV, add_assoc] using hAt5c
  have hAtLV6 : progAt prog pcAfterV (loadVar 0 6) :=
    by simpa using flatSubAt hAt5c' (off := 0) (loadVar 0 6) (by simp [phase5cProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hAtLT17 : progAt prog (pcAfterV + 3) (loadTape 1 17) :=
    flatSubAt hAt5c' (off := 3) (loadTape 1 17) (by simp [phase5cProg, loadTape]) (fun i hi => by simp [loadTape] at hi; interval_cases i <;> rfl)
  have hAtZ : progAt prog (pcAfterV + 7) (zeroLoop (pcAfterV + 7)) :=
    flatSubAt hAt5c' (off := 7) (zeroLoop (pcAfterV + 7)) (by simp [phase5cProg, zeroLoop])
      (fun i hi => by simp [zeroLoop] at hi; interval_cases i <;> simp [phase5cProg, zeroLoop, add_assoc])
  have hAtLV19 : progAt prog (pcAfterV + 15) (loadVar 0 19) :=
    flatSubAt hAt5c' (off := 15) (loadVar 0 19) (by simp [phase5cProg, loadVar]) (fun i hi => by simp [loadVar] at hi; interval_cases i <;> rfl)
  have hg145 : prog[pcAfterV + 18]? = some (.loadImm 1 1) := progAt_getElem? hAt5c' (by simp [phase5cProg]) _ rfl
  have hg146 : prog[pcAfterV + 19]? = some (.branchLt 0 1 afterMidFlushPc) := progAt_getElem? hAt5c' (by simp [phase5cProg]) _ rfl
  have h5a := phase5_guessEdges p hw hAt5a (by omega) hDisj1 hEB st hpc hh hr7 hmB hmEB hmBE
    (ℬ.numVerts * (6 * p + 150) + 5 * nExt + 54 + remFuel)
    (fun edgeA => ((acc : ZMod p) * ∏ v : Fin ℬ.numVerts, ℬ.table v (fun r => Sum.elim edgeA batchA (ℬ.wire v r))) * factor)
    (fun edgeA regs hr7E => by
      dsimp only
      let mEdge : ℕ → BitVec w := fun a =>
        if h : edgeBufBase ≤ a ∧ a < edgeBufBase + ℬ.numIntEdges then
          if edgeA ⟨a - edgeBufBase, by omega⟩ then BitVec.ofNat w 1 else 0
        else st.mem a
      have hmE_unch : ∀ a, a < edgeBufBase → mEdge a = st.mem a := fun a ha => by
        dsimp only [mEdge]; rw [dif_neg (by omega)]
      let stE : RAMState w := { st with pc := pc₀ + 16, regs := regs, mem := mEdge }
      obtain ⟨kV, rV, hkV, hrV7, dV⟩ := phase5_vertLoop p hw ℬ hTri hAt5bI
        (by simpa [add_assoc] using hAt5bH) (by simpa [add_assoc] using hAt5bP)
        (by simpa [add_assoc] using hAt5bM) (by simpa [add_assoc] using hAt5bA)
        hp2 hacc hDisj1 hBEnd hSBase hBB hEB
        edgeA batchA stE rfl hh hr7E
        (by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hmB)
        (by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hmBB)
        (by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hmEB)
        (by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hmAcc)
        (by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hmP)
        (by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hmBV)
        (by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hmBPtr)
        (fun v => by
          have hv := hmNet v
          have hdeg3 : ℬ.deg v ≤ 3 := hTri v
          refine ⟨by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hv.1, fun r => ?_,
            fun m => by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hv.2.2 m⟩
          have hr := hv.2.1 r
          cases hwr : ℬ.wire v r with
          | inl e => rw [hwr] at hr; exact ⟨by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hr.1,
              by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hr.2⟩
          | inr x => rw [hwr] at hr; exact ⟨by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hr.1,
              by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hr.2⟩)
        (fun e => by
          dsimp only [stE, mEdge]; rw [dif_pos (by omega)]
          have : edgeBufBase + e.1 - edgeBufBase = e.1 := by omega
          simp only [this])
        (fun x => by dsimp only [stE]; rw [hmE_unch _ (by omega)]; exact hmBatch x)
      let prodVal : ZMod p := (acc : ZMod p) * ∏ v : Fin ℬ.numVerts, ℬ.table v (fun r => Sum.elim edgeA batchA (ℬ.wire v r))
      let mV : ℕ → BitVec w := fun a =>
        if a = SBase + 8 then BitVec.ofNat w prodVal.val
        else if a = SBase + 16 then BitVec.ofNat w ℬ.numVerts
        else if a = SBase + 18 then BitVec.ofNat w (memBound + B_ptr + 16 * ℬ.numVerts)
        else mEdge a
      have hmV_unch : ∀ a, a ≠ SBase + 8 → a ≠ SBase + 16 → a ≠ SBase + 18 → a < edgeBufBase → mV a = st.mem a :=
        fun a h8 h16 h18 ha => by simp [mV, h8, h16, h18, hmE_unch a ha]
      have dZ1 := detExec_loadVar (dst := 0) (idx := 6) (SBase := SBase) (by decide) (by decide)
        hAtLV6 { st with pc := pcAfterV, regs := rV, mem := mV } rfl hh hrV7 (by omega)
      have hmV_6 : mV (SBase + 6) = BitVec.ofNat w batchBufBase := by
        rw [hmV_unch _ (by omega) (by omega) (by omega) (by omega)]; exact hmBB
      let rZ1 := Function.update (Function.update rV 6 (BitVec.ofNat w (SBase + 6))) 0 (BitVec.ofNat w batchBufBase)
      have dZ2 := detExec_loadTape (dst := 1) (idx := 17) (SBase := SBase) (memBound := memBound) (by decide) (by decide)
        hAtLT17 { st with pc := pcAfterV + 3, regs := rZ1, mem := mV } rfl hh (by simp [rZ1, hrV7]) (by omega)
        (by dsimp only; rw [hmV_unch _ (by omega) (by omega) (by omega) (by omega)]; exact hmB) (by omega)
      have hmV_17 : mV (memBound + 17) = BitVec.ofNat w nExt := by
        rw [hmV_unch _ (by omega) (by omega) (by omega) (by omega)]; exact hmNExt
      let rZ2 := Function.update (Function.update rZ1 6 (BitVec.ofNat w (memBound + 17))) 1 (BitVec.ofNat w nExt)
      obtain ⟨rZ3, hrZ3pres, dZ3⟩ := detExec_zeroLoop (by omega) (dst := batchBufBase) (n := nExt)
        hAtZ (by omega) { st with pc := pcAfterV + 7, regs := rZ2, mem := mV } rfl hh
        (by simp [rZ2, rZ1]) (by simp [rZ2])
      let mZ : ℕ → BitVec w := fun a => if batchBufBase ≤ a ∧ a < batchBufBase + nExt then 0 else mV a
      have hrZ3_7 : rZ3 7 = BitVec.ofNat w SBase := (hrZ3pres 7 (by decide)).trans (by simp [rZ2, rZ1, hrV7])
      have dZ4 := detExec_loadVar (dst := 0) (idx := 19) (SBase := SBase) (by decide) (by decide)
        hAtLV19 { st with pc := pcAfterV + 15, regs := rZ3, mem := mZ } rfl hh hrZ3_7 (by omega)
      have hmZ_19 : mZ (SBase + 19) = BitVec.ofNat w isFinal := by
        dsimp only [mZ]; rw [if_neg (by omega), hmV_unch _ (by omega) (by omega) (by omega) (by omega)]; exact hmIsF
      let rZ4 := Function.update (Function.update rZ3 6 (BitVec.ofNat w (SBase + 19))) 0 (BitVec.ofNat w isFinal)
      let rZ5 := Function.update rZ4 1 (BitVec.ofNat w 1)
      have dZ5 : DetExec prog 1 { st with pc := pcAfterV + 18, regs := rZ4, mem := mZ }
          { st with pc := pcAfterV + 19, regs := rZ5, mem := mZ } := by
        have := detExec_plain_one (st := { st with pc := pcAfterV + 18, regs := rZ4, mem := mZ }) hh hg145 rfl
        simpa [stepPlain, rZ5, add_assoc] using this
      have dZ6 : DetExec prog 1 { st with pc := pcAfterV + 19, regs := rZ5, mem := mZ }
          { st with pc := if isFinal = 0 then afterMidFlushPc else pc₀ + 147, regs := rZ5, mem := mZ } := by
        have h1nat : (BitVec.ofNat w 1).toNat = 1 := bv_toNat_ofNat_lt (Nat.one_lt_two_pow (by omega))
        by_cases h0 : isFinal = 0
        · rw [if_pos h0]
          have hlt : (rZ5 0).toNat < (rZ5 1).toNat := by simp [rZ5, rZ4, h0, h1nat]
          exact detExec_branchLt_true (st := { st with pc := pcAfterV + 19, regs := rZ5, mem := mZ }) hh hg146 hlt
        · rw [if_neg h0]
          have h1 : isFinal = 1 := by omega
          have hge : ¬ (rZ5 0).toNat < (rZ5 1).toNat := by simp [rZ5, rZ4, h1, h1nat]
          simpa [pcAfterV, add_assoc] using detExec_branchLt_false (st := { st with pc := pcAfterV + 19, regs := rZ5, mem := mZ }) hh hg146 hge
      have dV' : DetExec prog kV stE { st with pc := pcAfterV, regs := rV, mem := mV } := by
        simpa [stE, mV, prodVal, pcAfterV] using dV
      have dZ1' : DetExec prog 3 { st with pc := pcAfterV, regs := rV, mem := mV }
          { st with pc := pcAfterV + 3, regs := rZ1, mem := mV } := by
        simpa [rZ1, hmV_6] using dZ1
      have dZ2' : DetExec prog 4 { st with pc := pcAfterV + 3, regs := rZ1, mem := mV }
          { st with pc := pcAfterV + 7, regs := rZ2, mem := mV } := by
        simpa [rZ2, hmV_17, add_assoc] using dZ2
      have dZ3' : DetExec prog (5 * nExt + 4) { st with pc := pcAfterV + 7, regs := rZ2, mem := mV }
          { st with pc := pcAfterV + 15, regs := rZ3, mem := mZ } := by
        simpa [mZ, add_assoc] using dZ3
      have dZ4' : DetExec prog 3 { st with pc := pcAfterV + 15, regs := rZ3, mem := mZ }
          { st with pc := pcAfterV + 18, regs := rZ4, mem := mZ } := by
        simpa [rZ4, hmZ_19, add_assoc] using dZ4
      have dAll := ((((dV'.trans dZ1').trans dZ2').trans dZ3').trans dZ4').trans (dZ5.trans dZ6)
      obtain ⟨hhC, hevC⟩ := hCont prodVal.val prodVal.val_lt rZ5 mZ
        (by simp [rZ5, rZ4, hrZ3_7])
        (by dsimp only [mZ, mV]; rw [if_neg (by omega), if_pos rfl])
        (fun x => by dsimp only [mZ]; rw [if_pos (by omega)])
        (fun a h8 h16 h18 hbb heb => by
          dsimp only [mZ, mV, mEdge]; rw [if_neg hbb, if_neg h8, if_neg h16, if_neg h18, dif_neg heb])
      refine ⟨dAll.haltsWithin (by omega) (haltsWithin_mono prog (by omega) hhC), ?_⟩
      rw [dAll.evalCount_eq p (by omega), evalCount_eq_of_haltsWithin p prog hhC (by omega), hevC]
      rw [ZMod.natCast_zmod_val])
    fuel (by omega)
  refine ⟨h5a.1, ?_⟩
  rw [h5a.2, TensorNet.eval]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-! ## Section 6: Simulator Shell Assembly (`wrapSim`) & Equivalence with `Nat.rec` Predicates -/

private lemma evalCount_eq_rec (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram) :
    ∀ (n : ℕ) (st : RAMState w),
      evalCount p prog n st =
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
  | 0, _ => rfl
  | n + 1, st => by
    by_cases hh : st.halted = true
    · simp only [evalCount, hh, ↓reduceIte]
    · simp only [evalCount, hh, ↓reduceIte]
      cases prog[st.pc]? with
      | none => exact evalCount_eq_rec p prog n _
      | some instr =>
        cases instr <;> simp only [evalCount_eq_rec p prog n]

private lemma haltsWithin_eq_rec {w : ℕ} (prog : RAMProgram) :
    ∀ (n : ℕ) (st : RAMState w),
      haltsWithin prog n st =
        Nat.rec (motive := fun _ => RAMState w → Prop)
          (fun st => st.halted = true)
          (fun _ ih st => st.halted = true ∨ ∀ c : Bool, ih (ramStep prog st c).1) n st
  | 0, _ => rfl
  | n + 1, st => by
    simp only [haltsWithin, haltsWithin_eq_rec prog n]

private lemma detExec_iff_rec {w : ℕ} (prog : RAMProgram) :
    ∀ (k : ℕ) (s₁ s₂ : RAMState w),
      DetExec prog k s₁ s₂ ↔
        Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (ramStep prog s₁ false).1 s₂) k s₁ s₂
  | 0, s₁, s₂ => by
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact DetExec.refl _
  | k + 1, s₁, s₂ => by
    constructor
    · intro h
      cases h with
      | step hh hng h1 hrest =>
        exact ⟨hh, hng, (detExec_iff_rec prog k _ s₂).mp (by rwa [h1])⟩
    · rintro ⟨hh, hng, hrest⟩
      exact DetExec.step hh hng rfl ((detExec_iff_rec prog k _ s₂).mpr hrest)

/-- Full simulator shell combining Phase 1, relocated `progH3`, middle program, Phase 5, and Phase 6. -/
private def wrapSim (progH3 : RAMProgram) (mkMid : ℕ → ℕ → ℕ → RAMProgram)
    (midLen afterMidOff : ℕ) : RAMProgram :=
  let pc3 : ℕ := 54 + 3 * progH3.length + 1
  let pc5 : ℕ := pc3 + midLen
  let pc6 : ℕ := pc5 + 147
  phase1Prog ++ (relocH3 progH3 54 pc3 ++
    (mkMid pc3 pc5 pc6 ++ (phase5Prog pc5 (pc3 + afterMidOff) ++ phase6Prog pc6)))

private lemma wrapSim_spec (progH3 : RAMProgram) (mkMid : ℕ → ℕ → ℕ → RAMProgram)
    (midLen afterMidOff : ℕ)
    (hMidLen : (mkMid (54 + 3 * progH3.length + 1) (54 + 3 * progH3.length + 1 + midLen)
      (54 + 3 * progH3.length + 1 + midLen + 147)).length = midLen)
    (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (hw : 4 ≤ w) (hp2 : 2 * p < 2 ^ w)
    (D : ℕ → BitVec w) (R_D memBound hostLen T_H3 : ℕ)
    (hD0 : D 0 = BitVec.ofNat w R_D)
    (hD1 : D 1 = BitVec.ofNat w memBound)
    (hD2 : D 2 = BitVec.ofNat w 20)
    (hD3 : D 3 = BitVec.ofNat w hostLen)
    (hHostLe : hostLen < memBound)
    (hHostR : 20 + hostLen ≤ R_D)
    (hBound : memBound + R_D < 2 ^ (w - 1))
    (hH3Halt : ∀ coins : Fin T_H3 → Bool,
      (ramRun progH3 (fun a =>
        if a < hostLen then D (20 + a)
        else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
        else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
        else D a) T_H3 coins).1.halted = true)
    (remFuel T_Sim : ℕ)
    (hTSim : 4 * w + 7 * R_D + 7 * hostLen + 36 + 3 * T_H3 + remFuel ≤ T_Sim)
    (targetVal : { coins : Fin T_H3 → Bool //
      ramAccepts progH3 T_H3 (fun a =>
        if a < hostLen then D (20 + a)
        else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
        else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
        else D a) coins = true } → ZMod p)
    (hMid :
      let pc3 : ℕ := 54 + 3 * progH3.length + 1
      let pc5 : ℕ := pc3 + midLen
      let pc6 : ℕ := pc5 + 147
      let Sim : RAMProgram := wrapSim progH3 mkMid midLen afterMidOff
      let D_in : ℕ → BitVec w := fun a =>
        if a < hostLen then D (20 + a)
        else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
        else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
        else D a
      progAt Sim pc3 (mkMid pc3 pc5 pc6) →
      (∀ {nExt SBase' B_ptr batchBufBase edgeBufBase acc isFinal : ℕ}
         (ℬ : TensorNet (ZMod p) nExt),
         ℬ.isTrivalent →
         acc < p → isFinal ≤ 1 →
         memBound + 19 ≤ SBase' →
         memBound + B_ptr + 16 * ℬ.numVerts ≤ SBase' →
         SBase' + 32 ≤ batchBufBase →
         batchBufBase + nExt ≤ edgeBufBase →
         edgeBufBase + ℬ.numIntEdges < 2 ^ w →
         ∀ (batchA : Fin nExt → Bool) (st : RAMState w),
           st.pc = pc5 → st.halted = false →
           st.regs 7 = BitVec.ofNat w SBase' →
           st.mem SBase' = BitVec.ofNat w memBound →
           st.mem (SBase' + 6) = BitVec.ofNat w batchBufBase →
           st.mem (SBase' + 7) = BitVec.ofNat w edgeBufBase →
           st.mem (SBase' + 8) = BitVec.ofNat w acc →
           st.mem (SBase' + 19) = BitVec.ofNat w isFinal →
           st.mem (memBound + 11) = BitVec.ofNat w p →
           st.mem (memBound + 13) = BitVec.ofNat w ℬ.numVerts →
           st.mem (memBound + 14) = BitVec.ofNat w ℬ.numIntEdges →
           st.mem (memBound + 15) = BitVec.ofNat w B_ptr →
           st.mem (memBound + 17) = BitVec.ofNat w nExt →
           netEncodedAt ℬ st.mem (memBound + B_ptr) →
           (∀ x : Fin nExt, st.mem (batchBufBase + x.1) = if batchA x then BitVec.ofNat w 1 else 0) →
           ∀ (remF : ℕ) (factor : ZMod p),
             (∀ (acc' : ℕ) (_hacc' : acc' < p) (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
               regs 7 = BitVec.ofNat w SBase' →
               mem' (SBase' + 8) = BitVec.ofNat w acc' →
               (∀ x : Fin nExt, mem' (batchBufBase + x.1) = 0) →
               (∀ a, a ≠ SBase' + 8 → a ≠ SBase' + 16 → a ≠ SBase' + 18 →
                 ¬ (batchBufBase ≤ a ∧ a < batchBufBase + nExt) →
                 ¬ (edgeBufBase ≤ a ∧ a < edgeBufBase + ℬ.numIntEdges) → mem' a = st.mem a) →
               let targetPc := if isFinal = 0 then pc3 + afterMidOff else pc6
               let stC : RAMState w := { st with pc := targetPc, regs := regs, mem := mem' }
               haltsWithin Sim remF stC ∧ evalCount p Sim remF stC = (acc' : ZMod p) * factor) →
             ∀ (fuel : ℕ),
               6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * nExt + 65 + remF ≤ fuel →
               haltsWithin Sim fuel st ∧
               evalCount p Sim fuel st = (acc : ZMod p) * ℬ.eval batchA * factor) →
      (∀ {SBase' acc : ℕ},
         acc < p → SBase' + 32 < 2 ^ w → memBound + 19 < 2 ^ w →
         ∀ (st : RAMState w),
           st.pc = pc6 → st.halted = false →
           st.regs 7 = BitVec.ofNat w SBase' →
           st.mem SBase' = BitVec.ofNat w memBound →
           st.mem (SBase' + 8) = BitVec.ofNat w acc →
           st.mem (memBound + 12) = BitVec.ofNat w (Nat.clog 2 p) →
           ∀ (fuel : ℕ), 6 * Nat.clog 2 p + 15 ≤ fuel →
             haltsWithin Sim fuel st ∧ evalCount p Sim fuel st = (acc : ZMod p)) →
      ∀ (acc : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true })
        (regs : Fin 8 → BitVec w) (accFlag : Bool),
        let st3 : RAMState w :=
          { pc := pc3, regs := regs, mem := (ramRun progH3 D_in T_H3 acc.1).1.mem,
            halted := false, accepted := accFlag }
        haltsWithin Sim remFuel st3 ∧ evalCount p Sim remFuel st3 = targetVal acc) :
    let Sim : RAMProgram := wrapSim progH3 mkMid midLen afterMidOff
    let D_in : ℕ → BitVec w := fun a =>
      if a < hostLen then D (20 + a)
      else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
      else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
      else D a
    (∀ coins : Fin T_Sim → Bool, (ramRun Sim D T_Sim coins).1.halted = true) ∧
    ramAcceptCount p Sim T_Sim D =
      ∑ acc : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true },
        targetVal acc := by
  let pc3 : ℕ := 54 + 3 * progH3.length + 1
  let pc5 : ℕ := pc3 + midLen
  let pc6 : ℕ := pc5 + 147
  let Sim : RAMProgram := wrapSim progH3 mkMid midLen afterMidOff
  let D_in : ℕ → BitVec w := fun a =>
    if a < hostLen then D (20 + a)
    else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
    else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
    else D a
  -- Split `progAt Sim` cleanly across the 5 right-associated blocks
  have hAtSelf : progAt Sim 0 Sim := fun i hi => by simp [hi]
  have hS1 := progAt_split (p₁ := phase1Prog)
    (p₂ := relocH3 progH3 54 pc3 ++ (mkMid pc3 pc5 pc6 ++ (phase5Prog pc5 (pc3 + afterMidOff) ++ phase6Prog pc6))) hAtSelf
  have hAt1 : progAt Sim 0 phase1Prog := hS1.1
  have hS2 := progAt_split (p₁ := relocH3 progH3 54 pc3)
    (p₂ := mkMid pc3 pc5 pc6 ++ (phase5Prog pc5 (pc3 + afterMidOff) ++ phase6Prog pc6))
    (by simpa [phase1Prog_length] using hS1.2)
  have hAt2 : progAt Sim 54 (relocH3 progH3 54 pc3) := hS2.1
  have hS3 := progAt_split (p₁ := mkMid pc3 pc5 pc6)
    (p₂ := phase5Prog pc5 (pc3 + afterMidOff) ++ phase6Prog pc6)
    (by
      have h := hS2.2
      rw [relocH3_length, show 54 + (3 * progH3.length + 1) = pc3 by omega] at h
      exact h)
  have hAt3 : progAt Sim pc3 (mkMid pc3 pc5 pc6) := hS3.1
  have hS4 := progAt_split (p₁ := phase5Prog pc5 (pc3 + afterMidOff))
    (p₂ := phase6Prog pc6)
    (by
      have h := hS3.2
      rw [hMidLen] at h
      exact h)
  have hAt5 : progAt Sim pc5 (phase5Prog pc5 (pc3 + afterMidOff)) := hS4.1
  have hAt6 : progAt Sim pc6 (phase6Prog pc6) := by
    have h := hS4.2
    rw [phase5Prog_length] at h
    exact h
  -- Instantiate Phase 5 and Phase 6 specs for `Sim`
  have hP5 : ∀ {nExt SBase' B_ptr batchBufBase edgeBufBase acc isFinal : ℕ}
      (ℬ : TensorNet (ZMod p) nExt),
      ℬ.isTrivalent → acc < p → isFinal ≤ 1 →
      memBound + 19 ≤ SBase' → memBound + B_ptr + 16 * ℬ.numVerts ≤ SBase' →
      SBase' + 32 ≤ batchBufBase → batchBufBase + nExt ≤ edgeBufBase →
      edgeBufBase + ℬ.numIntEdges < 2 ^ w →
      ∀ (batchA : Fin nExt → Bool) (st : RAMState w),
        st.pc = pc5 → st.halted = false → st.regs 7 = BitVec.ofNat w SBase' →
        st.mem SBase' = BitVec.ofNat w memBound →
        st.mem (SBase' + 6) = BitVec.ofNat w batchBufBase →
        st.mem (SBase' + 7) = BitVec.ofNat w edgeBufBase →
        st.mem (SBase' + 8) = BitVec.ofNat w acc →
        st.mem (SBase' + 19) = BitVec.ofNat w isFinal →
        st.mem (memBound + 11) = BitVec.ofNat w p →
        st.mem (memBound + 13) = BitVec.ofNat w ℬ.numVerts →
        st.mem (memBound + 14) = BitVec.ofNat w ℬ.numIntEdges →
        st.mem (memBound + 15) = BitVec.ofNat w B_ptr →
        st.mem (memBound + 17) = BitVec.ofNat w nExt →
        netEncodedAt ℬ st.mem (memBound + B_ptr) →
        (∀ x : Fin nExt, st.mem (batchBufBase + x.1) = if batchA x then BitVec.ofNat w 1 else 0) →
        ∀ (remF : ℕ) (factor : ZMod p),
          (∀ (acc' : ℕ) (_hacc' : acc' < p) (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
            regs 7 = BitVec.ofNat w SBase' → mem' (SBase' + 8) = BitVec.ofNat w acc' →
            (∀ x : Fin nExt, mem' (batchBufBase + x.1) = 0) →
            (∀ a, a ≠ SBase' + 8 → a ≠ SBase' + 16 → a ≠ SBase' + 18 →
              ¬ (batchBufBase ≤ a ∧ a < batchBufBase + nExt) →
              ¬ (edgeBufBase ≤ a ∧ a < edgeBufBase + ℬ.numIntEdges) → mem' a = st.mem a) →
            let targetPc := if isFinal = 0 then pc3 + afterMidOff else pc6
            let stC : RAMState w := { st with pc := targetPc, regs := regs, mem := mem' }
            haltsWithin Sim remF stC ∧ evalCount p Sim remF stC = (acc' : ZMod p) * factor) →
          ∀ (fuel : ℕ),
            6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * nExt + 65 + remF ≤ fuel →
            haltsWithin Sim fuel st ∧ evalCount p Sim fuel st = (acc : ZMod p) * ℬ.eval batchA * factor :=
    fun ℬ hTri hacc hisF h1 h2 h3 h4 h5 bA st hpc hh hr7 hmB hmBB hmEB hmAcc hmIsF hmP hmBV hmBE hmBP hmNE hmNet hmBch remF fac hC f hf =>
      phase5_spec p hw ℬ hTri hAt5 hp2 hacc hisF h1 h2 h3 h4 h5 bA st hpc hh hr7 hmB hmBB hmEB hmAcc hmIsF hmP hmBV hmBE hmBP hmNE hmNet hmBch remF fac hC f hf
  have hP6 : ∀ {SBase' acc : ℕ},
      acc < p → SBase' + 32 < 2 ^ w → memBound + 19 < 2 ^ w →
      ∀ (st : RAMState w),
        st.pc = pc6 → st.halted = false → st.regs 7 = BitVec.ofNat w SBase' →
        st.mem SBase' = BitVec.ofNat w memBound → st.mem (SBase' + 8) = BitVec.ofNat w acc →
        st.mem (memBound + 12) = BitVec.ofNat w (Nat.clog 2 p) →
        ∀ (fuel : ℕ), 6 * Nat.clog 2 p + 15 ≤ fuel →
          haltsWithin Sim fuel st ∧ evalCount p Sim fuel st = (acc : ZMod p) :=
    fun hacc hS hM st hpc hh hr7 hmB hmAcc hmKp f hf =>
      phase6_spec p hw hAt6 hp2 hacc hS hM st hpc hh hr7 hmB hmAcc hmKp f hf
  have hMidRun := hMid hAt3 hP5 hP6
  -- Memory-indexed target function agreeing with `targetVal acc` on every accepting path `acc`
  let valMem : (ℕ → BitVec w) → ZMod p := fun m =>
    if h : ∃ acc : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true },
        (ramRun progH3 D_in T_H3 acc.1).1.mem = m
    then targetVal h.choose else 0
  have hvalMem_eq : ∀ acc : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true },
      valMem (ramRun progH3 D_in T_H3 acc.1).1.mem = targetVal acc := fun acc => by
    have hex : ∃ a : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true },
        (ramRun progH3 D_in T_H3 a.1).1.mem = (ramRun progH3 D_in T_H3 acc.1).1.mem := ⟨acc, rfl⟩
    dsimp only [valMem]; rw [dif_pos hex]
    have h1 := (hMidRun hex.choose (fun _ => 0) false).2
    have h2 := (hMidRun acc (fun _ => 0) false).2
    rw [hex.choose_spec] at h1
    exact h1.symm.trans h2
  -- Phase 1 deterministic execution
  have dP1 := phase1_spec hw hAt1 D R_D memBound hostLen hD0 hD1 hD2 hD3 hHostLe hHostR hBound
  -- Phase 2 (`relocH3_sim`) starting from `RAMState.init w D_in`
  have hP2 := relocH3_sim p (by omega) Sim progH3 54 pc3 hAt2 remFuel valMem T_H3 (RAMState.init w D_in) rfl
    (fun coins => by rw [← ramRun_eq_ramRunFrom]; exact hH3Halt coins)
    (fun coins hr2 hrh hra regs accFlag => by
      have haccB : ramAccepts progH3 T_H3 D_in coins = true := by
        unfold ramAccepts; rw [ramRun_eq_ramRunFrom]; simp [hr2, hrh, hra]
      let accSub : { c : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in c = true } := ⟨coins, haccB⟩
      have hmemEq : (ramRunFrom progH3 (RAMState.init w D_in) T_H3 coins).1.mem =
          (ramRun progH3 D_in T_H3 accSub.1).1.mem := by rw [ramRun_eq_ramRunFrom]
      obtain ⟨hhM, hevM⟩ := hMidRun accSub regs accFlag
      rw [← hmemEq] at hhM hevM
      refine ⟨hhM, ?_⟩
      rw [hevM, ← hvalMem_eq accSub, hmemEq])
    (T_Sim - (4 * w + 7 * R_D + 7 * hostLen + 36)) (by omega)
  have hstR_eq : ({ RAMState.init w D_in with
        pc := if (RAMState.init w D_in).pc < progH3.length then 54 + 3 * (RAMState.init w D_in).pc else 54 + 3 * progH3.length } : RAMState w) =
      { pc := 54, regs := fun _ => 0, mem := D_in, halted := false, accepted := false } := by
    simp only [RAMState.init, mul_zero, add_zero]
    split_ifs with h
    · rfl
    · have h0 : progH3.length = 0 := by omega
      simp [h0]
  rw [hstR_eq] at hP2
  have hhTot : haltsWithin Sim T_Sim (RAMState.init w D) := dP1.haltsWithin (by omega) hP2.1
  refine ⟨fun coins => by rw [ramRun_eq_ramRunFrom]; exact haltsWithin_implies_halted Sim hhTot coins, ?_⟩
  rw [ramAcceptCount_eq_evalCount, dP1.evalCount_eq p (by omega), hP2.2]
  -- Convert `∑ coins : Fin T_H3 → Bool, if ramAccepts ... then valMem ... else 0` to subtype sum
  simp_rw [← ramRun_eq_ramRunFrom]
  have hsum : (∑ coins : Fin T_H3 → Bool,
      let r := ramRun progH3 D_in T_H3 coins
      if r.2 && r.1.halted && r.1.accepted then valMem r.1.mem else 0) =
      ∑ coins ∈ Finset.univ.filter (fun c => ramAccepts progH3 T_H3 D_in c = true),
        valMem (ramRun progH3 D_in T_H3 coins).1.mem := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => by simp [ramAccepts]
  rw [hsum, ← Finset.sum_coe_sort (Finset.univ.filter (fun c => ramAccepts progH3 T_H3 D_in c = true))]
  let eFilt : ↥(Finset.univ.filter (fun c : Fin T_H3 → Bool => ramAccepts progH3 T_H3 D_in c = true)) ≃
      { c : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in c = true } :=
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv eFilt _ targetVal (fun x => hvalMem_eq (eFilt x))

end SimpleOmega94.SpeedupRAM

/-! ## Top-level `theorem solution` (matches `Thm_SimpleOmega94_speedup_ram_shell.lean` byte-for-byte) -/

theorem solution :
    let progAt : SimpleOmega94.RAMProgram → ℕ → SimpleOmega94.RAMProgram → Prop := fun prog pc₀ sub =>
      ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]
    let evalCount : ∀ (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ}, SimpleOmega94.RAMProgram → ℕ → SimpleOmega94.RAMState w → ZMod p :=
      fun p _ {w} prog n =>
        Nat.rec (motive := fun _ => SimpleOmega94.RAMState w → ZMod p)
          (fun st => if st.halted && st.accepted then 1 else 0)
          (fun _ ih st =>
            if st.halted then (if st.accepted then 1 else 0)
            else
              match prog[st.pc]? with
              | some (.guessBit _) =>
                ih (SimpleOmega94.ramStep prog st false).1 + ih (SimpleOmega94.ramStep prog st true).1
              | _ =>
                ih (SimpleOmega94.ramStep prog st false).1) n
    let haltsWithin : ∀ {w : ℕ}, SimpleOmega94.RAMProgram → ℕ → SimpleOmega94.RAMState w → Prop :=
      fun {w} prog n =>
        Nat.rec (motive := fun _ => SimpleOmega94.RAMState w → Prop)
          (fun st => st.halted = true)
          (fun _ ih st => st.halted = true ∨ ∀ c : Bool, ih (SimpleOmega94.ramStep prog st c).1) n
    let detExec : ∀ {w : ℕ}, SimpleOmega94.RAMProgram → ℕ → SimpleOmega94.RAMState w → SimpleOmega94.RAMState w → Prop :=
      fun {w} prog k =>
        Nat.rec (motive := fun _ => SimpleOmega94.RAMState w → SimpleOmega94.RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (SimpleOmega94.ramStep prog s₁ false).1 s₂) k
    let netEncodedAt : ∀ {p w nExt : ℕ} [Fact (Nat.Prime p)],
        SimpleOmega94.TensorNet (ZMod p) nExt → (ℕ → BitVec w) → ℕ → Prop :=
      fun {_ w _} _ ℬ mem B_base =>
        ∀ v : Fin ℬ.numVerts,
          let vp := B_base + 16 * v.1
          mem vp = BitVec.ofNat w (ℬ.deg v) ∧
          (∀ r : Fin (ℬ.deg v),
            match ℬ.wire v r with
            | Sum.inl e =>
              mem (vp + 1 + 2 * r.1) = 0 ∧ mem (vp + 1 + 2 * r.1 + 1) = BitVec.ofNat w e.1
            | Sum.inr x =>
              mem (vp + 1 + 2 * r.1) = BitVec.ofNat w 1 ∧
              mem (vp + 1 + 2 * r.1 + 1) = BitVec.ofNat w x.1) ∧
          (∀ m : Fin 8,
            mem (vp + 7 + m.1) = BitVec.ofNat w (ℬ.table v fun r => Nat.testBit m.1 r.1).val)
    ∃ (mkDiag : SimpleOmega94.RAMProgram → SimpleOmega94.RAMProgram)
      (wrapSim : SimpleOmega94.RAMProgram → (ℕ → ℕ → ℕ → SimpleOmega94.RAMProgram) → ℕ → ℕ → SimpleOmega94.RAMProgram)
      (findAnchorProg : ℕ → SimpleOmega94.RAMProgram)
      (zeroLoopProg : ℕ → SimpleOmega94.RAMProgram)
      (emitPktProg : ℕ → SimpleOmega94.RAMProgram),
      -- (1) Unconditional diagonalization wrapper
      (∀ (Sim : SimpleOmega94.RAMProgram) (p : ℕ) [Fact (Nat.Prime p)] (w T : ℕ) (D : ℕ → BitVec w),
        1 ≤ w → 6 ≤ T →
        SimpleOmega94.ramAcceptCount p (mkDiag Sim) T D = 1 + SimpleOmega94.ramAcceptCount p Sim (T - 6) D) ∧
      -- (2) `findAnchorProg` (len 8)
      (∀ pc₀, (findAnchorProg pc₀).length = 8) ∧
      (∀ {w : ℕ} (_hw : 2 ≤ w) {prog : SimpleOmega94.RAMProgram} {pc₀ : ℕ},
        progAt prog pc₀ (findAnchorProg pc₀) →
        ∀ (st : SimpleOmega94.RAMState w), st.pc = pc₀ → st.halted = false →
          ∃ regs' : Fin 8 → BitVec w,
            (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
            regs' 0 = BitVec.ofNat w (2 ^ (w - 1)) ∧
            detExec prog (4 * w + 2) st { st with pc := pc₀ + 8, regs := regs' }) ∧
      -- (3) `zeroLoopProg` (len 8)
      (∀ pc₀, (zeroLoopProg pc₀).length = 8) ∧
      (∀ {w : ℕ} (_hw : 2 ≤ w) {prog : SimpleOmega94.RAMProgram} {pc₀ dst n : ℕ},
        progAt prog pc₀ (zeroLoopProg pc₀) →
        dst + n < 2 ^ w →
        ∀ (st : SimpleOmega94.RAMState w), st.pc = pc₀ → st.halted = false →
          st.regs 0 = BitVec.ofNat w dst → st.regs 1 = BitVec.ofNat w n →
          ∃ regs' : Fin 8 → BitVec w,
            (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
            detExec prog (5 * n + 4) st
              { st with
                pc := pc₀ + 8
                regs := regs'
                mem := fun a => if dst ≤ a ∧ a < dst + n then 0 else st.mem a }) ∧
      -- (4) `emitPktProg` (len 43)
      (∀ pc₀, (emitPktProg pc₀).length = 43) ∧
      (∀ {w : ℕ} (_hw : 4 ≤ w) {prog : SimpleOmega94.RAMProgram}
        {pc₀ SBase memBound bitPos curPkts : ℕ},
        progAt prog pc₀ (emitPktProg pc₀) →
        memBound + 19 ≤ SBase →
        SBase + 32 ≤ bitPos →
        bitPos + 10 * w < 2 ^ w →
        curPkts + 1 < 2 ^ w →
        ∀ (st : SimpleOmega94.RAMState w), st.pc = pc₀ → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem SBase = BitVec.ofNat w memBound →
          st.mem (memBound + 7) = BitVec.ofNat w w →
          st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
          st.mem (SBase + 12) = BitVec.ofNat w bitPos →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          ∀ (pkt : Fin 10 → BitVec w),
            (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
            ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
              detExec prog steps st
                { st with
                  pc := pc₀ + 43
                  regs := regs'
                  mem := fun a =>
                    if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                    else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                    else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                      let d := a - bitPos
                      if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                      then BitVec.ofNat w 1 else 0
                    else st.mem a }) ∧
      -- (5) Full simulator shell composition (Phases 1 + 2 + middle + 5 + 6)
      (∀ (progH3 : SimpleOmega94.RAMProgram) (mkMid : ℕ → ℕ → ℕ → SimpleOmega94.RAMProgram) (midLen afterMidOff : ℕ),
        let pc3 : ℕ := 54 + 3 * progH3.length + 1
        let pc5 : ℕ := pc3 + midLen
        let pc6 : ℕ := pc5 + 147
        let Sim : SimpleOmega94.RAMProgram := wrapSim progH3 mkMid midLen afterMidOff
        (mkMid pc3 pc5 pc6).length = midLen →
        ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (_hw : 4 ≤ w) (_hp2 : 2 * p < 2 ^ w)
          (D : ℕ → BitVec w) (R_D memBound hostLen T_H3 : ℕ),
          D 0 = BitVec.ofNat w R_D →
          D 1 = BitVec.ofNat w memBound →
          D 2 = BitVec.ofNat w 20 →
          D 3 = BitVec.ofNat w hostLen →
          hostLen < memBound →
          20 + hostLen ≤ R_D →
          memBound + R_D < 2 ^ (w - 1) →
          let D_in : ℕ → BitVec w := fun a =>
            if a < hostLen then D (20 + a)
            else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
            else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
            else D a
          (∀ coins : Fin T_H3 → Bool, (SimpleOmega94.ramRun progH3 D_in T_H3 coins).1.halted = true) →
          ∀ (remFuel T_Sim : ℕ),
            4 * w + 7 * R_D + 7 * hostLen + 36 + 3 * T_H3 + remFuel ≤ T_Sim →
            ∀ (targetVal : { coins : Fin T_H3 → Bool // SimpleOmega94.ramAccepts progH3 T_H3 D_in coins = true } → ZMod p),
              -- Middle-program contract given `progAt Sim pc3`, Phase 5 at `pc5`, and Phase 6 at `pc6`
              (progAt Sim pc3 (mkMid pc3 pc5 pc6) →
               -- Phase 5 callable spec at `pc5` (dispatches to `pc3 + afterMidOff` on `isFinal=0`, `pc6` on `isFinal=1`)
               (∀ {nExt SBase' B_ptr batchBufBase edgeBufBase acc isFinal : ℕ}
                  (ℬ : SimpleOmega94.TensorNet (ZMod p) nExt),
                  ℬ.isTrivalent →
                  acc < p → isFinal ≤ 1 →
                  memBound + 19 ≤ SBase' →
                  memBound + B_ptr + 16 * ℬ.numVerts ≤ SBase' →
                  SBase' + 32 ≤ batchBufBase →
                  batchBufBase + nExt ≤ edgeBufBase →
                  edgeBufBase + ℬ.numIntEdges < 2 ^ w →
                  ∀ (batchA : Fin nExt → Bool) (st : SimpleOmega94.RAMState w),
                    st.pc = pc5 → st.halted = false →
                    st.regs 7 = BitVec.ofNat w SBase' →
                    st.mem SBase' = BitVec.ofNat w memBound →
                    st.mem (SBase' + 6) = BitVec.ofNat w batchBufBase →
                    st.mem (SBase' + 7) = BitVec.ofNat w edgeBufBase →
                    st.mem (SBase' + 8) = BitVec.ofNat w acc →
                    st.mem (SBase' + 19) = BitVec.ofNat w isFinal →
                    st.mem (memBound + 11) = BitVec.ofNat w p →
                    st.mem (memBound + 13) = BitVec.ofNat w ℬ.numVerts →
                    st.mem (memBound + 14) = BitVec.ofNat w ℬ.numIntEdges →
                    st.mem (memBound + 15) = BitVec.ofNat w B_ptr →
                    st.mem (memBound + 17) = BitVec.ofNat w nExt →
                    netEncodedAt ℬ st.mem (memBound + B_ptr) →
                    (∀ x : Fin nExt, st.mem (batchBufBase + x.1) = if batchA x then BitVec.ofNat w 1 else 0) →
                    ∀ (remF : ℕ) (factor : ZMod p),
                      (∀ (acc' : ℕ) (_hacc' : acc' < p) (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
                        regs 7 = BitVec.ofNat w SBase' →
                        mem' (SBase' + 8) = BitVec.ofNat w acc' →
                        (∀ x : Fin nExt, mem' (batchBufBase + x.1) = 0) →
                        (∀ a, a ≠ SBase' + 8 → a ≠ SBase' + 16 → a ≠ SBase' + 18 →
                          ¬ (batchBufBase ≤ a ∧ a < batchBufBase + nExt) →
                          ¬ (edgeBufBase ≤ a ∧ a < edgeBufBase + ℬ.numIntEdges) → mem' a = st.mem a) →
                        let targetPc := if isFinal = 0 then pc3 + afterMidOff else pc6
                        let stC : SimpleOmega94.RAMState w := { st with pc := targetPc, regs := regs, mem := mem' }
                        haltsWithin Sim remF stC ∧ evalCount p Sim remF stC = (acc' : ZMod p) * factor) →
                      ∀ (fuel : ℕ),
                        6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * nExt + 65 + remF ≤ fuel →
                        haltsWithin Sim fuel st ∧
                        evalCount p Sim fuel st = (acc : ZMod p) * ℬ.eval batchA * factor) →
               -- Phase 6 callable spec at `pc6`
               (∀ {SBase' acc : ℕ},
                  acc < p → SBase' + 32 < 2 ^ w → memBound + 19 < 2 ^ w →
                  ∀ (st : SimpleOmega94.RAMState w),
                    st.pc = pc6 → st.halted = false →
                    st.regs 7 = BitVec.ofNat w SBase' →
                    st.mem SBase' = BitVec.ofNat w memBound →
                    st.mem (SBase' + 8) = BitVec.ofNat w acc →
                    st.mem (memBound + 12) = BitVec.ofNat w (Nat.clog 2 p) →
                    ∀ (fuel : ℕ), 6 * Nat.clog 2 p + 15 ≤ fuel →
                      haltsWithin Sim fuel st ∧ evalCount p Sim fuel st = (acc : ZMod p)) →
               -- Every accepting path of `progH3` leads to `targetVal acc`
               ∀ (acc : { coins : Fin T_H3 → Bool // SimpleOmega94.ramAccepts progH3 T_H3 D_in coins = true })
                 (regs : Fin 8 → BitVec w) (accFlag : Bool),
                 let st3 : SimpleOmega94.RAMState w :=
                   { pc := pc3, regs := regs, mem := (SimpleOmega94.ramRun progH3 D_in T_H3 acc.1).1.mem,
                     halted := false, accepted := accFlag }
                 haltsWithin Sim remFuel st3 ∧ evalCount p Sim remFuel st3 = targetVal acc) →
              (∀ coins : Fin T_Sim → Bool, (SimpleOmega94.ramRun Sim D T_Sim coins).1.halted = true) ∧
              SimpleOmega94.ramAcceptCount p Sim T_Sim D =
                ∑ acc : { coins : Fin T_H3 → Bool // SimpleOmega94.ramAccepts progH3 T_H3 D_in coins = true },
                  targetVal acc) := by
  refine ⟨SimpleOmega94.SpeedupRAM.mkDiagProg, SimpleOmega94.SpeedupRAM.wrapSim,
    SimpleOmega94.SpeedupRAM.findAnchor, SimpleOmega94.SpeedupRAM.zeroLoop,
    SimpleOmega94.SpeedupRAM.emitPkt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Sim p _ w T D hw hT
    exact SimpleOmega94.SpeedupRAM.diagProg_acceptCount p Sim w T D hw hT
  · intro pc₀; rfl
  · intro w hw prog pc₀ hAt st hpc hh
    obtain ⟨regs', hp, h0, hd⟩ := SimpleOmega94.SpeedupRAM.detExec_findAnchor hw hAt st hpc hh
    exact ⟨regs', hp, h0, (SimpleOmega94.SpeedupRAM.detExec_iff_rec prog _ _ _).mp hd⟩
  · intro pc₀; rfl
  · intro w hw prog pc₀ dst n hAt hdn st hpc hh hr0 hr1
    obtain ⟨regs', hp, hd⟩ := SimpleOmega94.SpeedupRAM.detExec_zeroLoop hw hAt hdn st hpc hh hr0 hr1
    exact ⟨regs', hp, (SimpleOmega94.SpeedupRAM.detExec_iff_rec prog _ _ _).mp hd⟩
  · intro pc₀; exact SimpleOmega94.SpeedupRAM.emitPkt_length pc₀
  · intro w hw prog pc₀ SBase memBound bitPos curPkts hAt h1 h2 h3 h4 st hpc hh hr7 hmB hmW hmW1 hmBP hmCP pkt hpkt
    obtain ⟨steps, regs', hst, hr7', hd⟩ :=
      SimpleOmega94.SpeedupRAM.detExec_emitPkt hw hAt h1 h2 h3 h4 st hpc hh hr7 hmB hmW hmW1 hmBP hmCP pkt hpkt
    exact ⟨steps, regs', hst, hr7', (SimpleOmega94.SpeedupRAM.detExec_iff_rec prog _ _ _).mp hd⟩
  · intro progH3 mkMid midLen afterMidOff
    dsimp only
    intro hMidLen p _ w hw hp2 D R_D memBound hostLen T_H3
      hD0 hD1 hD2 hD3 hHostLe hHostR hBound
      hH3Halt remFuel T_Sim hTSim targetVal hMid
    refine SimpleOmega94.SpeedupRAM.wrapSim_spec progH3 mkMid midLen afterMidOff hMidLen
      p w hw hp2 D R_D memBound hostLen T_H3 hD0 hD1 hD2 hD3 hHostLe hHostR hBound hH3Halt
      remFuel T_Sim hTSim targetVal ?_
    dsimp only
    intro hAt3 hP5 hP6 acc regs accFlag
    have hRes := hMid hAt3
      (fun {nExt SBase' B_ptr batchBufBase edgeBufBase acc' isFinal} ℬ hTri hacc hisF h1 h2 h3 h4 h5 bA st hpc hh hr7 hmB hmBB hmEB hmAcc hmIsF hmP hmBV hmBE hmBP hmNE hmNet hmBch remF fac hC f hf => by
        have h := hP5 ℬ hTri hacc hisF h1 h2 h3 h4 h5 bA st hpc hh hr7 hmB hmBB hmEB hmAcc hmIsF hmP hmBV hmBE hmBP hmNE hmNet hmBch remF fac
          (fun a ha r m hr hm hb hpres => by
            obtain ⟨hhC, hevC⟩ := hC a ha r m hr hm hb hpres
            rw [← SimpleOmega94.SpeedupRAM.haltsWithin_eq_rec] at hhC
            rw [← SimpleOmega94.SpeedupRAM.evalCount_eq_rec] at hevC
            exact ⟨hhC, hevC⟩) f hf
        exact ⟨by rw [← SimpleOmega94.SpeedupRAM.haltsWithin_eq_rec]; exact h.1,
               by rw [← SimpleOmega94.SpeedupRAM.evalCount_eq_rec]; exact h.2⟩)
      (fun {SBase' acc'} hacc hS hM st hpc hh hr7 hmB hmAcc hmKp f hf => by
        have h := hP6 hacc hS hM st hpc hh hr7 hmB hmAcc hmKp f hf
        exact ⟨by rw [← SimpleOmega94.SpeedupRAM.haltsWithin_eq_rec]; exact h.1,
               by rw [← SimpleOmega94.SpeedupRAM.evalCount_eq_rec]; exact h.2⟩)
      acc regs accFlag
    exact ⟨by rw [SimpleOmega94.SpeedupRAM.haltsWithin_eq_rec]; exact hRes.1,
           by rw [SimpleOmega94.SpeedupRAM.evalCount_eq_rec]; exact hRes.2⟩
