-- Prove2me | solution 1 for MaoLowDegree.Counterexample.tl_dsl_top
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:46:42.972694+00:00
-- url     : https://prove2.me/submissions/15cb2b9b-9841-4efd-a5d1-212c2e65dfa8

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
set_option autoImplicit false


namespace MaoLowDegree.Counterexample
namespace DSL

theorem step_basic (A : BitProgram) (n : ℕ) (input advice : List Bool) (c : Bool)
    (d : DState) (o : ℕ) (i : BitInstr) (hi : isBasic i = true)
    (hc : A.code.getD o BitInstr.halt = i) :
    bitStep A n input advice c (d.toBit o) =
      (basicEff (addressModulus A n) input advice c d i).toBit (o + 1) := by
  cases i <;> simp_all [bitStep, DState.toBit, basicEff, isBasic] <;> congr

theorem step_zeroJump (A : BitProgram) (n : ℕ) (input advice : List Bool) (c : Bool)
    (d : DState) (o r L : ℕ) (hc : A.code.getD o BitInstr.halt = BitInstr.zeroJump r L) :
    bitStep A n input advice c (d.toBit o) = d.toBit (if d.reg r = 0 then L else o + 1) := by
  simp_all [bitStep, DState.toBit] <;> congr

theorem step_jump (A : BitProgram) (n : ℕ) (input advice : List Bool) (c : Bool)
    (d : DState) (o L : ℕ) (hc : A.code.getD o BitInstr.halt = BitInstr.jump L) :
    bitStep A n input advice c (d.toBit o) = d.toBit L := by
  simp_all [bitStep, DState.toBit]

theorem runFrom_add (A : BitProgram) (n : ℕ) (input advice : List Bool) (coins : ℕ → Bool)
    (a b : ℕ) : ∀ (t₀ : ℕ) (s : BitState),
    runFrom A n input advice coins t₀ s (a + b) =
      runFrom A n input advice coins (t₀ + a) (runFrom A n input advice coins t₀ s a) b := by
  induction a with
  | zero => intro t₀ s; simp [runFrom]
  | succ a ih =>
    intro t₀ s
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [runFrom]
    rw [ih]; congr 1; omega

theorem runFrom_succ' (A : BitProgram) (n : ℕ) (input advice : List Bool) (coins : ℕ → Bool)
    (t₀ : ℕ) (s : BitState) (k : ℕ) :
    runFrom A n input advice coins t₀ s (k + 1) =
      bitStep A n input advice (coins (t₀ + k)) (runFrom A n input advice coins t₀ s k) := by
  rw [runFrom_add]; simp [runFrom]

theorem runBits_eq_runFrom' (A : BitProgram) (n : ℕ) (input advice : List Bool)
    (coins : ℕ → Bool) (t : ℕ) :
    runBits A n input advice coins t = runFrom A n input advice coins 0 {} t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom_succ', ← ih]; simp [runBits]

theorem compile_length (p : Stmt) : ∀ o, (p.compile o).length = p.len := by
  induction p with
  | ins i => intro o; rfl
  | seq p q ihp ihq => intro o; simp [Stmt.compile, Stmt.len, ihp, ihq]
  | ite r p q ihp ihq => intro o; simp [Stmt.compile, Stmt.len, ihp, ihq]; omega
  | loop r b ih => intro o; simp [Stmt.compile, Stmt.len, ih]
  | skip => intro o; rfl

theorem getD_append_left' {α : Type} (l₁ l₂ : List α) (k : ℕ) (x : α) (h : k < l₁.length) :
    (l₁ ++ l₂).getD k x = l₁.getD k x := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (l₁ l₂ : List α) (k : ℕ) (x : α) :
    (l₁ ++ l₂).getD (l₁.length + k) x = l₂.getD k x := by
  simp [List.getD, List.getElem?_append_right]

theorem sim (A : BitProgram) (n : ℕ) (input advice : List Bool) (coins : ℕ → Bool)
    (p : Stmt) (t t' : ℕ) (d d' : DState)
    (h : Exec (addressModulus A n) input advice coins p t d t' d') :
    ∀ o : ℕ, p.WF →
    (∀ k < p.len, A.code.getD (o + k) BitInstr.halt = (p.compile o).getD k BitInstr.halt) →
    t ≤ t' ∧ runFrom A n input advice coins t (d.toBit o) (t' - t) = d'.toBit (o + p.len) := by
  induction h with
  | ins i t d =>
    intro o hwf hcode
    have h0 := hcode 0 (by simp [Stmt.len])
    simp only [add_zero, Stmt.compile] at h0
    refine ⟨by omega, ?_⟩
    rw [show t + 1 - t = 0 + 1 by omega]
    simp only [runFrom]
    exact step_basic A n input advice (coins t) d o i hwf (by simpa using h0)
  | skip t d => intro o _ _; simp [runFrom, Stmt.len]
  | @seq p q t t₁ t₂ d d₁ d₂ _ _ ihp ihq =>
    intro o hwf hcode
    have hp := ihp o hwf.1 (by
      intro k hk
      rw [hcode k (by simp [Stmt.len]; omega)]
      simp only [Stmt.compile]
      rw [getD_append_left' _ _ _ _ (by rw [compile_length]; exact hk)])
    have hq := ihq (o + p.len) hwf.2 (by
      intro k hk
      rw [add_assoc, hcode (p.len + k) (by simp [Stmt.len]; omega)]
      simp only [Stmt.compile]
      have := getD_append_right' (p.compile o) (q.compile (o + p.len)) k BitInstr.halt
      rw [compile_length] at this
      exact this)
    refine ⟨by omega, ?_⟩
    rw [show t₂ - t = (t₁ - t) + (t₂ - t₁) by omega, runFrom_add, hp.2,
      show t + (t₁ - t) = t₁ by omega, hq.2]
    simp [Stmt.len, add_assoc]
  | @iteZ r p q t t' d d' hz _ ih =>
    intro o hwf hcode
    have h0 := hcode 0 (by simp [Stmt.len])
    simp only [add_zero, Stmt.compile] at h0
    have hs : bitStep A n input advice (coins t) (d.toBit o) = d.toBit (o + q.len + 2) := by
      rw [step_zeroJump A n input advice _ d o r (o + q.len + 2) (by simpa using h0)]
      simp [hz]
    have hp := ih (o + q.len + 2) hwf.1 (by
      intro k hk
      rw [show o + q.len + 2 + k = o + (q.len + 2 + k) by omega,
        hcode (q.len + 2 + k) (by simp [Stmt.len]; omega)]
      simp only [Stmt.compile]
      have := getD_append_right'
        ([BitInstr.zeroJump r (o + q.len + 2)] ++ q.compile (o + 1) ++
          [BitInstr.jump (o + q.len + 2 + p.len)]) (p.compile (o + q.len + 2)) k BitInstr.halt
      simp only [List.length_append, compile_length, List.length_singleton] at this
      rw [show q.len + 2 + k = 1 + q.len + 1 + k by omega]
      exact this)
    refine ⟨by omega, ?_⟩
    rw [show t' - t = 0 + 1 + (t' - (t + 1)) by omega, runFrom_add]
    simp only [runFrom, zero_add]
    rw [hs, hp.2]; congr 1; simp [Stmt.len]; omega
  | @iteNZ r p q t t' d d' hz _ ih =>
    intro o hwf hcode
    have h0 := hcode 0 (by simp [Stmt.len])
    simp only [add_zero, Stmt.compile] at h0
    have hs : bitStep A n input advice (coins t) (d.toBit o) = d.toBit (o + 1) := by
      rw [step_zeroJump A n input advice _ d o r (o + q.len + 2) (by simpa using h0)]
      simp [hz]
    have hq := ih (o + 1) hwf.2 (by
      intro k hk
      rw [show o + 1 + k = o + (1 + k) by omega, hcode (1 + k) (by simp [Stmt.len]; omega)]
      simp only [Stmt.compile, List.append_assoc]
      have := getD_append_right' [BitInstr.zeroJump r (o + q.len + 2)]
        (q.compile (o + 1) ++ ([BitInstr.jump (o + q.len + 2 + p.len)] ++
          p.compile (o + q.len + 2))) k BitInstr.halt
      simp only [List.length_singleton] at this
      rw [this, getD_append_left' _ _ _ _ (by rw [compile_length]; exact hk)])
    have hj : A.code.getD (o + 1 + q.len) BitInstr.halt = BitInstr.jump (o + q.len + 2 + p.len) := by
      rw [show o + 1 + q.len = o + (1 + q.len) by omega, hcode (1 + q.len) (by simp [Stmt.len]; omega)]
      simp only [Stmt.compile, List.append_assoc]
      have := getD_append_right' [BitInstr.zeroJump r (o + q.len + 2)]
        (q.compile (o + 1) ++ ([BitInstr.jump (o + q.len + 2 + p.len)] ++
          p.compile (o + q.len + 2))) q.len BitInstr.halt
      simp only [List.length_singleton] at this
      rw [this]
      have := getD_append_right' (q.compile (o + 1))
          ([BitInstr.jump (o + q.len + 2 + p.len)] ++ p.compile (o + q.len + 2)) 0 BitInstr.halt
      rw [compile_length, add_zero] at this
      rw [this]; simp
    refine ⟨by omega, ?_⟩
    rw [show t' + 1 - t = (0 + 1 + (t' - (t + 1))) + 1 by omega, runFrom_add, runFrom_add]
    simp only [runFrom, zero_add]
    rw [hs, hq.2]
    rw [step_jump A n input advice _ d' (o + 1 + q.len) _ hj]
    congr 1; simp [Stmt.len]; omega
  | @loopExit r b t d hz =>
    intro o hwf hcode
    have h0 := hcode 0 (by simp [Stmt.len])
    simp only [add_zero, Stmt.compile] at h0
    refine ⟨by omega, ?_⟩
    rw [show t + 1 - t = 0 + 1 by omega]
    simp only [runFrom]
    rw [step_zeroJump A n input advice _ d o r (o + b.len + 2) (by simpa using h0)]
    simp [hz, Stmt.len, add_assoc]
  | @loopStep r b t t₁ t₂ d d₁ d₂ hz _ _ ihb ihl =>
    intro o hwf hcode
    have h0 := hcode 0 (by simp [Stmt.len])
    simp only [add_zero, Stmt.compile] at h0
    have hs : bitStep A n input advice (coins t) (d.toBit o) = d.toBit (o + 1) := by
      rw [step_zeroJump A n input advice _ d o r (o + b.len + 2) (by simpa using h0)]
      simp [hz]
    have hb := ihb (o + 1) hwf (by
      intro k hk
      rw [show o + 1 + k = o + (1 + k) by omega, hcode (1 + k) (by simp [Stmt.len]; omega)]
      simp only [Stmt.compile, List.append_assoc]
      have := getD_append_right' [BitInstr.zeroJump r (o + b.len + 2)]
        (b.compile (o + 1) ++ [BitInstr.jump o]) k BitInstr.halt
      simp only [List.length_singleton] at this
      rw [this, getD_append_left' _ _ _ _ (by rw [compile_length]; exact hk)])
    have hj : A.code.getD (o + 1 + b.len) BitInstr.halt = BitInstr.jump o := by
      rw [show o + 1 + b.len = o + (1 + b.len) by omega, hcode (1 + b.len) (by simp [Stmt.len]; omega)]
      simp only [Stmt.compile, List.append_assoc]
      have := getD_append_right' [BitInstr.zeroJump r (o + b.len + 2)]
        (b.compile (o + 1) ++ [BitInstr.jump o]) b.len BitInstr.halt
      simp only [List.length_singleton] at this
      rw [this]
      have := getD_append_right' (b.compile (o + 1)) [BitInstr.jump o] 0 BitInstr.halt
      rw [compile_length, add_zero] at this
      rw [this]; simp
    have hl := ihl o hwf hcode
    refine ⟨by omega, ?_⟩
    rw [show t₂ - t = ((0 + 1 + (t₁ - (t + 1))) + 1) + (t₂ - (t₁ + 1)) by omega,
      runFrom_add, runFrom_add, runFrom_add]
    simp only [runFrom, zero_add]
    rw [hs, hb.2, step_jump A n input advice _ d₁ (o + 1 + b.len) _ hj,
      show t + (1 + (t₁ - (t + 1)) + 1) = t₁ + 1 by omega, hl.2]

end DSL
end MaoLowDegree.Counterexample

namespace MaoLowDegree.Counterexample
namespace DSL

theorem bitStep_halted (A : BitProgram) (n : ℕ) (input advice : List Bool) (c : Bool)
    (s : BitState) (h : s.halted = true) : bitStep A n input advice c s = s := by
  simp [bitStep, h]

theorem runBits_halted_mono (A : BitProgram) (n : ℕ) (input advice : List Bool)
    (coins : ℕ → Bool) (k : ℕ) (h : (runBits A n input advice coins k).halted = true) :
    ∀ j, runBits A n input advice coins (k + j) = runBits A n input advice coins k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc]; simp only [runBits]; rw [ih]; exact bitStep_halted _ _ _ _ _ _ h

theorem runBits_halted_of_le (A : BitProgram) (n : ℕ) (input advice : List Bool)
    (coins : ℕ → Bool) (k k' : ℕ) (hk : k ≤ k') (h : (runBits A n input advice coins k).halted = true) :
    runBits A n input advice coins k' = runBits A n input advice coins k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact runBits_halted_mono A n input advice coins k h j

theorem top (q : ℕ) (p : Stmt) (hwf : p.WF) (n : ℕ) (input advice : List Bool)
    (coins : ℕ → Bool) (t' : ℕ) (d' : DState)
    (h : Exec (modQ q n) input advice coins p 0 DState.init t' d') :
    (runBits (mkProgram q p) n input advice coins (t' + 1)).halted = true ∧
    (runBits (mkProgram q p) n input advice coins (t' + 1)).output = d'.output ∧
    ∀ k ≤ t', (runBits (mkProgram q p) n input advice coins k).halted = false := by
  have hs := sim (mkProgram q p) n input advice coins p 0 t' DState.init d' h 0 hwf (by
    intro k hk
    simp only [mkProgram, zero_add]
    exact getD_append_left' _ _ _ _ (by rw [compile_length]; exact hk))
  have hrun : runBits (mkProgram q p) n input advice coins t' = d'.toBit p.len := by
    rw [runBits_eq_runFrom']
    have := hs.2
    simp only [Nat.sub_zero, zero_add] at this
    exact this
  have hhalt : (mkProgram q p).code.getD p.len BitInstr.halt = BitInstr.halt := by
    simp only [mkProgram]
    have := getD_append_right' (p.compile 0) [BitInstr.halt] 0 BitInstr.halt
    rw [compile_length, add_zero] at this
    rw [this]; simp
  have hstep : runBits (mkProgram q p) n input advice coins (t' + 1) =
      { d'.toBit p.len with halted := true } := by
    simp only [runBits]; rw [hrun]
    simp [bitStep, DState.toBit, List.getD] at hhalt ⊢
    simp [hhalt]
  refine ⟨by rw [hstep], by rw [hstep]; rfl, ?_⟩
  intro k hk
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  have := runBits_halted_of_le _ _ _ _ _ k t' hk hc
  rw [hrun] at this
  have h2 := congrArg BitState.halted this
  simp [DState.toBit] at h2
  rw [h2] at hc; exact absurd hc (by simp)

theorem bitStep_nocoin (A : BitProgram) (hA : HasNoCoins A) (n : ℕ) (input advice : List Bool)
    (c c' : Bool) (s : BitState) : bitStep A n input advice c s = bitStep A n input advice c' s := by
  rcases hh : s.halted with _ | _
  · cases hi : A.code.getD s.pc BitInstr.halt
    case coin dst =>
      exfalso
      apply hA dst
      have : A.code[s.pc]? = some (BitInstr.coin dst) := by
        cases h' : A.code[s.pc]? with
        | none => simp [List.getD, h'] at hi
        | some x => simp [List.getD, h'] at hi; rw [hi]
      exact List.mem_of_getElem? this
    all_goals (simp only [List.getD] at hi; simp [bitStep, hh, hi])
  · simp [bitStep, hh]

theorem runBits_nocoin (A : BitProgram) (hA : HasNoCoins A) (n : ℕ) (input advice : List Bool)
    (coins coins' : ℕ → Bool) (t : ℕ) :
    runBits A n input advice coins t = runBits A n input advice coins' t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [runBits]; rw [ih]; exact bitStep_nocoin A hA n input advice _ _ _

theorem probE_const {α : Type} [Fintype α] (p : PMF α) (P : Prop) :
    probE p (fun _ => P) = if P then 1 else 0 := by
  unfold probE
  by_cases hP : P
  · simp only [hP, if_true]
    have := p.tsum_coe; rw [tsum_fintype] at this; exact this
  · simp [hP]

theorem coinfree_outputMass (A : BitProgram) (hA : HasNoCoins A) (n : ℕ)
    (input advice : List Bool) (t : ℕ) (o : List Bool)
    (hhalt : (runBits A n input advice (fun _ => false) t).halted = true)
    (hout : (runBits A n input advice (fun _ => false) t).output = o) (out : List Bool) :
    outputMass A n input advice out = if out = o then 1 else 0 := by
  set R := fun k => runBits A n input advice (fun _ => false) k with hR
  have hex : ∃ k, (R k).halted = true := ⟨t, hhalt⟩
  set τ := Nat.find hex with hτ
  have hτh : (R τ).halted = true := Nat.find_spec hex
  have hτle : τ ≤ t := Nat.find_min' hex hhalt
  have hlt : ∀ k < τ, (R k).halted = false := by
    intro k hk; have := Nat.find_min hex hk; simpa using this
  have hge : ∀ k, τ ≤ k → R k = R τ := fun k hk =>
    runBits_halted_of_le A n input advice _ τ k hk hτh
  have hoτ : (R τ).output = o := by rw [← hout]; exact (congrArg BitState.output (hge t hτle)).symm
  have h0 : (R 0).halted = false := rfl
  have hτpos : 0 < τ := by
    rcases Nat.eq_zero_or_pos τ with h | h
    · rw [h] at hτh; rw [hτh] at h0; exact absurd h0 (by simp)
    · exact h
  unfold outputMass
  have key : ∀ k : ℕ, probE (PMF.uniformOfFintype (Fin k → Bool)) (fun c =>
      let coins := extendCoins c
      let s := runBits A n input advice coins k
      s.halted = true ∧ s.output = out ∧
        (k = 0 ∨ (runBits A n input advice coins (k - 1)).halted = false)) =
      if k = τ then (if out = o then 1 else 0) else 0 := by
    intro k
    have hfun : (fun c : Fin k → Bool =>
      let coins := extendCoins c
      let s := runBits A n input advice coins k
      s.halted = true ∧ s.output = out ∧
        (k = 0 ∨ (runBits A n input advice coins (k - 1)).halted = false)) =
      fun _ => ((R k).halted = true ∧ (R k).output = out ∧
        (k = 0 ∨ (R (k - 1)).halted = false)) := by
      funext c
      simp only [hR]
      rw [runBits_nocoin A hA n input advice _ (fun _ => false) k,
        runBits_nocoin A hA n input advice _ (fun _ => false) (k - 1)]
    rw [hfun, probE_const]
    by_cases hk : k = τ
    · subst hk
      have : (R (τ - 1)).halted = false := hlt _ (by omega)
      by_cases ho : out = o
      · simp [hτh, hoτ, ho, this]
      · simp only [if_true, ho, if_false]
        rw [if_neg]; rintro ⟨_, h2, _⟩; exact ho (h2.symm.trans hoτ)
    · rw [if_neg hk, if_neg]
      rintro ⟨h1, _, h3⟩
      rcases Nat.lt_or_gt_of_ne hk with h | h
      · rw [hlt k h] at h1; exact absurd h1 (by simp)
      · rcases h3 with h3 | h3
        · omega
        · rw [hge (k - 1) (by omega), hτh] at h3; exact absurd h3 (by simp)
  simp_rw [key]
  rw [tsum_ite_eq]

end DSL
end MaoLowDegree.Counterexample

open MaoLowDegree.Counterexample

theorem solution (q : ℕ) (p : DSL.Stmt) (hwf : p.WF) (n : ℕ) (input advice : List Bool)
    (coins : ℕ → Bool) (t' : ℕ) (d' : DSL.DState)
    (h : DSL.Exec (DSL.modQ q n) input advice coins p 0 DSL.DState.init t' d') :
    (runBits (DSL.mkProgram q p) n input advice coins (t' + 1)).halted = true ∧
    (runBits (DSL.mkProgram q p) n input advice coins (t' + 1)).output = d'.output ∧
    ∀ k ≤ t', (runBits (DSL.mkProgram q p) n input advice coins k).halted = false := by
  exact DSL.top q p hwf n input advice coins t' d' h
