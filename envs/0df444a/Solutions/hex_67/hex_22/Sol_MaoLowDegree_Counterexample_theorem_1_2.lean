-- Prove2me | solution 1 for MaoLowDegree.Counterexample.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:20:12.035276+00:00
-- url     : https://prove2.me/submissions/b16e6d2f-ca61-4e54-9f3f-2dec147297a2

import Theorems.hex_59.hex_02.Thm_MaoLowDegree_Counterexample_tl_test_program
import Theorems.hex_15.hex_fc.Thm_MaoLowDegree_Counterexample_tl_sampler
import Theorems.hex_6d.hex_d0.Thm_MaoLowDegree_Counterexample_tl_construction
import Theorems.hex_c0.hex_8b.Thm_MaoLowDegree_Counterexample_tl_vecLaw_uniform
import Theorems.hex_8c.hex_cb.Thm_MaoLowDegree_Counterexample_tl_vecLaw_perm
import Theorems.hex_15.hex_15.Thm_MaoLowDegree_Counterexample_tl_advantage_zero
import Theorems.hex_fe.hex_92.Thm_MaoLowDegree_Counterexample_tl_planted
import Theorems.hex_27.hex_00.Thm_MaoLowDegree_Counterexample_tl_null

open Classical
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

namespace MaoLowDegree.Counterexample

theorem tl_nocoins_run (A : BitProgram) (hA : HasNoCoins A) (n : ℕ) (input advice : List Bool)
    (coins coins' : ℕ → Bool) (t : ℕ) :
    runBits A n input advice coins t = runBits A n input advice coins' t :=
  DSL.runBits_nocoin A hA n input advice coins coins' t

theorem haltsWithin_mono (A : BitProgram) (n : ℕ) (input advice : List Bool) (t t' : ℕ)
    (htt : t ≤ t') (h : HaltsWithin A n input advice t) : HaltsWithin A n input advice t' := by
  intro coins
  rw [DSL.runBits_halted_of_le A n input advice coins t t' htt (h coins)]
  exact h coins

theorem tl_quadratic_poly (A : BitProgram) (h : QuadraticTest A) : PolynomialTest A := by
  obtain ⟨hA, hq, C, N, hC, hbig, hall⟩ := h
  choose τ hτh hτo using hall
  let F : ℕ → ℕ := fun n => if hn : n < N then
      (Finset.univ : Finset (Graph n)).sup (fun Y => τ n Y) else 0
  let Tm : ℕ := (Finset.range N).sup F
  have hTm : ∀ n < N, ∀ Y : Graph n, τ n Y ≤ Tm := by
    intro n hn Y
    have h1 : (Finset.univ : Finset (Graph n)).sup (fun Y => τ n Y) ≤ Tm := by
      have h2 : F n ≤ Tm := Finset.le_sup (f := F) (Finset.mem_range.2 hn)
      have h3 : F n = (Finset.univ : Finset (Graph n)).sup (fun Y => τ n Y) := dif_pos hn
      rw [← h3]; exact h2
    exact le_trans (Finset.le_sup (f := fun Y => τ n Y) (Finset.mem_univ Y)) h1
  refine ⟨hq, C + Tm, 2, by omega, ?_⟩
  intro n Y
  have hH : HaltsWithin A n (graphInput Y) [] (τ n Y) := by
    intro coins
    rw [tl_nocoins_run A hA n _ _ coins (fun _ => false)]; exact hτh n Y
  refine ⟨?_, ?_⟩
  · by_cases hn : N ≤ n
    · apply haltsWithin_mono _ _ _ _ _ _ _ (hbig n hn Y)
      calc C * n ^ 2 ≤ C * (n + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ (C + Tm) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    · apply haltsWithin_mono _ _ _ _ _ _ _ hH
      calc τ n Y ≤ Tm := hTm n (by omega) Y
        _ ≤ (C + Tm) * 1 := by omega
        _ ≤ (C + Tm) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  · intro coins t ht
    rw [tl_nocoins_run A hA n _ _ coins (fun _ => false)] at ht ⊢
    have hτ := hτh n Y
    rcases le_total t (τ n Y) with hle | hle
    · rw [← DSL.runBits_halted_of_le A n _ _ _ t (τ n Y) hle ht]; exact hτo n Y
    · rw [DSL.runBits_halted_of_le A n _ _ _ (τ n Y) t hle hτ]; exact hτo n Y

end MaoLowDegree.Counterexample

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample.MainGlue
open MaoLowDegree.Counterexample

theorem quad_poly (A : BitProgram) (h : QuadraticTest A) : PolynomialTest A :=
  MaoLowDegree.Counterexample.tl_quadratic_poly A h


def trivData (r n : ℕ) : TData r n :=
  { m := 0, K := 0, pts := fun _ _ => Fin.elim0, coef := fun k => Fin.elim0 k }

lemma log2_le_logb (n : ℕ) (hn : 1 ≤ n) : (Nat.log2 n : ℝ) ≤ log₂ (n : ℝ) := by
  unfold log₂
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have h2 : 2 ^ Nat.log2 n ≤ n := by
    rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
  have : ((2:ℝ) ^ Nat.log2 n) ≤ (n:ℝ) := by exact_mod_cast h2
  have hpos : (0:ℝ) < 2 ^ Nat.log2 n := by positivity
  calc (Nat.log2 n : ℝ) * Real.log 2 = Real.log ((2:ℝ) ^ Nat.log2 n) := by
        rw [Real.log_pow]
    _ ≤ Real.log n := Real.log_le_log hpos this

lemma logb_ge_one (n : ℕ) (hn : 2 ≤ n) : (1:ℝ) ≤ log₂ (n : ℝ) := by
  unfold log₂
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)

lemma tendsto_logb : Tendsto (fun n : ℕ => log₂ (n : ℝ)) atTop atTop := by
  unfold log₂
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.log_pos (by norm_num : (1:ℝ) < 2))


lemma labelProb_eq {n : ℕ} (A : BitProgram) (B : ℕ) (Q : GraphLaw n) (b : Bool)
    (hA : ∀ Y : Graph n, ∀ out : List Bool,
      outputMass A n (graphInput Y) [] out = if out = [tlTest B Y] then 1 else 0) :
    labelProbability A Q b = prob Q (fun Y => tlTest B Y = b) := by
  unfold labelProbability prob probE
  congr 1
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  rw [hA Y [b]]
  by_cases h : tlTest B Y = b
  · simp [h]
  · have : ¬ ([b] = [tlTest B Y]) := by
      intro h'; apply h; simp at h'; exact h'.symm
    simp [h, this]

lemma pow_bound (M : ℕ) : ∀ k : ℕ, M * (2 * M + 2 + k + 1) ≤ 2 ^ (2 * M + 2 + k) := by
  have hM : M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
  intro k
  induction k with
  | zero =>
    have h1 : 2 * M + 3 ≤ 2 ^ (M + 2) := by
      rw [pow_add]; omega
    calc M * (2 * M + 2 + 0 + 1) = M * (2 * M + 3) := by ring
      _ ≤ 2 ^ M * 2 ^ (M + 2) := Nat.mul_le_mul (by omega) h1
      _ = 2 ^ (2 * M + 2 + 0) := by rw [← pow_add]; ring_nf
  | succ k ih =>
    have h2 : M ≤ 2 ^ (2 * M + 2 + k) := by
      have : 2 ^ M ≤ 2 ^ (2 * M + 2 + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc M * (2 * M + 2 + (k + 1) + 1) = M * (2 * M + 2 + k + 1) + M := by ring
      _ ≤ 2 ^ (2 * M + 2 + k) + 2 ^ (2 * M + 2 + k) := Nat.add_le_add ih h2
      _ = 2 ^ (2 * M + 2 + (k + 1)) := by rw [show 2 * M + 2 + (k + 1) = (2 * M + 2 + k) + 1 by ring, pow_succ]; ring

lemma ev_log (M : ℕ) : ∀ᶠ n : ℕ in atTop, M * (Nat.log2 n + 1) ≤ n + 1 := by
  filter_upwards [eventually_ge_atTop (2 ^ (2 * M + 2))] with n hn
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := 2 * M + 2); omega
  have hl : 2 * M + 2 ≤ Nat.log2 n := (Nat.le_log2 hn0).2 hn
  obtain ⟨k, hk⟩ : ∃ k, Nat.log2 n = 2 * M + 2 + k := ⟨Nat.log2 n - (2 * M + 2), by omega⟩
  have h1 := pow_bound M k
  have h2 : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 hn0).1 le_rfl
  rw [hk] at h2 ⊢
  omega

theorem part1 (r : ℕ) (hr : 3 ≤ r) :
    ∃ c εᵣ : ℝ, 0 < c ∧ 0 < εᵣ ∧ εᵣ < 1 ∧
      ∃ P : GraphFamily, ∃ A : BitProgram,
        (∀ n : ℕ, PermutationInvariant (P n)) ∧
        (∀ᶠ n : ℕ in atTop,
          MarginalUniform (P n) (degreeThreshold r c n) ∧
          advantage (P n) (degreeThreshold r c n) = 0) ∧
        QuadraticTest A ∧
        (∀ ε : Rate, ε.val ≤ εᵣ → StronglyDistinguishes A (fun n => noise ε (P n))) ∧
        ExactAdviceSampler r P := by
  obtain ⟨c, hc, M, hcon⟩ := tl_construction r hr
  obtain ⟨B₀, hB₀1, hB₀⟩ := tl_planted r M (by omega)
  obtain ⟨B₁, hB₁⟩ := tl_null
  set B := max B₀ (max B₁ 1) with hBdef
  have hBB₀ : B₀ ≤ B := le_max_left _ _
  have hBB₁ : B₁ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB1 : 1 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨ε₀, hε₀, hε₀1, hpl⟩ := hB₀ B hBB₀
  obtain ⟨A, hAq, hAout⟩ := tl_test_program B hB1
  obtain ⟨S, hS, enc, ⟨Cl, hlen⟩, ⟨Ct, pt, hCt, htime⟩, hmass⟩ := tl_sampler r (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcon.and (ev_log M))
  let Dsel : (n : ℕ) → TData r n := fun n =>
    if h : N ≤ n then Classical.choose (hN n h).1 else trivData r n
  have hDsel : ∀ n, N ≤ n → (Dsel n).m ≤ M * (Nat.log2 n + 1) ∧ (Dsel n).K ≤ (Dsel n).m ^ r ∧
      WiseIndependent (Dsel n).vecs (2 * degreeThreshold r c n) := by
    intro n hn
    have e : Dsel n = Classical.choose (hN n hn).1 := dif_pos hn
    rw [e]
    exact Classical.choose_spec (hN n hn).1
  have hsize : ∀ n, (Dsel n).m ≤ n + 1 ∧ (Dsel n).K ≤ (n + 1) ^ r := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨hm, hK, -⟩ := hDsel n hn
      have hm' : (Dsel n).m ≤ n + 1 := le_trans hm (hN n hn).2
      exact ⟨hm', le_trans hK (Nat.pow_le_pow_left hm' r)⟩
    · have e : Dsel n = trivData r n := dif_neg hn
      rw [e]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hDsmall : ∀ n, ¬ N ≤ n → (Dsel n).m = 0 ∧ (Dsel n).K = 0 := by
    intro n hn
    have e : Dsel n = trivData r n := dif_neg hn
    rw [e]
    exact ⟨rfl, rfl⟩
  refine ⟨c, ε₀, hc, hε₀, hε₀1, fun n => vecLaw (Dsel n).vecs, A,
    fun n => tl_vecLaw_perm _, ?_, hAq, ?_, ?_⟩
  · -- exact low-degree agreement
    filter_upwards [eventually_ge_atTop N] with n hn
    have hu := tl_vecLaw_uniform (Dsel n).vecs (degreeThreshold r c n) (hDsel n hn).2.2
    exact ⟨hu, tl_advantage_zero _ _ hu⟩
  · -- strong distinction
    intro ε hε
    obtain ⟨Nt, hNt⟩ := eventually_atTop.1 hAout
    refine ⟨?_, ?_⟩
    · have ht := hpl ε hε Dsel (by
        filter_upwards [eventually_ge_atTop N] with n hn
        exact (hDsel n hn).1)
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop Nt] with n hn
      exact (labelProb_eq A B _ true (hNt n hn)).symm
    · refine (hB₁ B hBB₁).congr' ?_
      filter_upwards [eventually_ge_atTop Nt] with n hn
      exact (labelProb_eq A B _ false (hNt n hn)).symm
  · -- exact sampler
    refine ⟨S, hS, fun n => enc n (Dsel n), ?_, ⟨Ct, pt, hCt, fun n => htime n (Dsel n) (hsize n).1 (hsize n).2⟩,
      fun n Y => hmass n (Dsel n) (hsize n).1 (hsize n).2 Y⟩
    · -- advice length
      refine ⟨(Cl : ℝ) * (4 * M + 1 + (2 * M) ^ (2 * r) + (2 * M) ^ r) + 1, by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop (max N 2)] with n hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
      obtain ⟨hm, hK, -⟩ := hDsel n hnN
      set L := log₂ (n : ℝ) with hL
      have hL1 : 1 ≤ L := logb_ge_one n hn2
      have hl : (Nat.log2 n : ℝ) ≤ L := log2_le_logb n (by omega)
      have hmR : ((Dsel n).m : ℝ) ≤ 2 * M * L := by
        have : ((Dsel n).m : ℝ) ≤ M * ((Nat.log2 n : ℝ) + 1) := by exact_mod_cast hm
        nlinarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
      have hKR : ((Dsel n).K : ℝ) ≤ ((Dsel n).m : ℝ) ^ r := by exact_mod_cast hK
      have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
      have hlen' := hlen n (Dsel n)
      have hm0 : (0:ℝ) ≤ (Dsel n).m := Nat.cast_nonneg _
      have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
      have hmr : ((Dsel n).m : ℝ) ^ r ≤ (2 * M) ^ r * L ^ (2 * r) := by
        calc ((Dsel n).m : ℝ) ^ r ≤ (2 * M * L) ^ r := pow_le_pow_left₀ hm0 hmR r
          _ = (2 * M) ^ r * L ^ r := by rw [mul_pow]
          _ ≤ (2 * M) ^ r * L ^ (2 * r) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ hL1 (by omega)
      have hm2r : ((Dsel n).m : ℝ) ^ (2 * r) ≤ (2 * M) ^ (2 * r) * L ^ (2 * r) := by
        calc ((Dsel n).m : ℝ) ^ (2 * r) ≤ (2 * M * L) ^ (2 * r) := pow_le_pow_left₀ hm0 hmR _
          _ = (2 * M) ^ (2 * r) * L ^ (2 * r) := by rw [mul_pow]
      have hKm : ((Dsel n).K : ℝ) * ((Dsel n).m : ℝ) ^ r ≤ (2 * M) ^ (2 * r) * L ^ (2 * r) := by
        calc ((Dsel n).K : ℝ) * ((Dsel n).m : ℝ) ^ r ≤ ((Dsel n).m : ℝ) ^ r * ((Dsel n).m : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right hKR (by positivity)
          _ = ((Dsel n).m : ℝ) ^ (2 * r) := by rw [← pow_add]; ring_nf
          _ ≤ _ := hm2r
      have hnL : (1:ℝ) ≤ n * L := by nlinarith
      have hlenR : ((enc n (Dsel n)).length : ℝ) ≤
          Cl * (n * (Dsel n).m + (Dsel n).K * (Dsel n).m ^ r + (Dsel n).K + (Dsel n).m + 1) := by
        exact_mod_cast hlen'
      have hCl : (0:ℝ) ≤ Cl := Nat.cast_nonneg _
      have hL2r : (0:ℝ) ≤ L ^ (2 * r) := by positivity
      have hsum : ((n:ℝ) * (Dsel n).m + (Dsel n).K * (Dsel n).m ^ r + (Dsel n).K + (Dsel n).m + 1) ≤
          (4 * M + 1 + (2 * M) ^ (2 * r) + (2 * M) ^ r) * ((n:ℝ) * L + L ^ (2 * r)) := by
        have h1 : (n:ℝ) * (Dsel n).m ≤ 2 * M * (n * L) := by nlinarith
        have h2 : ((Dsel n).m : ℝ) ≤ 2 * M * (n * L) := by nlinarith
        have h3 : ((Dsel n).K : ℝ) ≤ (2 * M) ^ r * L ^ (2 * r) := le_trans hKR hmr
        have hp1 : (0:ℝ) ≤ (2 * M) ^ r := by positivity
        have hp2 : (0:ℝ) ≤ (2 * M) ^ (2 * r) := by positivity
        nlinarith
      calc ((enc n (Dsel n)).length : ℝ)
          ≤ Cl * (n * (Dsel n).m + (Dsel n).K * (Dsel n).m ^ r + (Dsel n).K + (Dsel n).m + 1) := hlenR
        _ ≤ Cl * ((4 * M + 1 + (2 * M) ^ (2 * r) + (2 * M) ^ r) * ((n:ℝ) * L + L ^ (2 * r))) :=
            mul_le_mul_of_nonneg_left hsum hCl
        _ ≤ ((Cl : ℝ) * (4 * M + 1 + (2 * M) ^ (2 * r) + (2 * M) ^ r) + 1) *
              ((n:ℝ) * L + L ^ (2 * r)) := by
            have : (0:ℝ) ≤ (n:ℝ) * L + L ^ (2 * r) := by positivity
            nlinarith

theorem part2 : ¬ PolynomialTimeLowDegreeConjecture := by
  intro hconj
  obtain ⟨c, εᵣ, hc, hε, hε1, P, A, hperm, hev, hquad, hdist, -⟩ := part1 3 le_rfl
  let ε : Rate := ⟨εᵣ / 2, ⟨by positivity, by linarith⟩⟩
  refine hconj P hperm ⟨1/2, by norm_num, degreeThreshold 3 c, ?_, ⟨0, ?_⟩⟩ ε
    (show (0:ℝ) < εᵣ / 2 by positivity) (show εᵣ / 2 < 1 by linarith) A (quad_poly A hquad)
    (hdist ε (show εᵣ / 2 ≤ εᵣ by linarith))
  · -- (log₂ n)^{3/2} ≤ ⌊c (log₂ n)^2⌋
    have hL := tendsto_logb
    filter_upwards [hL.eventually_ge_atTop (max 1 ((2 / c) ^ 2))] with n hn
    set L := log₂ (n : ℝ)
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hn
    have hLc : (2 / c) ^ 2 ≤ L := le_trans (le_max_right _ _) hn
    unfold degreeThreshold
    have hfl : c * L ^ (3 - 1) - 1 ≤ (⌊c * L ^ (3 - 1)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (c * L ^ (3 - 1)); linarith
    refine le_trans ?_ hfl
    have hsq : 2 / c ≤ Real.sqrt L := by
      rw [show (2 / c) = Real.sqrt ((2 / c) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hLc
    have hrp : L ^ ((1:ℝ) + 1/2) = L * Real.sqrt L := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrp]
    have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
    have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
    have : c * Real.sqrt L ≥ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at this; linarith
    have h2 : L ^ (3 - 1) = L * L := by norm_num [sq]
    rw [h2]
    have hLs : 1 ≤ L * Real.sqrt L := by
      have : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; linarith
      nlinarith
    have key : c * (L * L) = (c * Real.sqrt L) * (L * Real.sqrt L) := by
      have : L * L = L * (Real.sqrt L * Real.sqrt L) := by rw [hsL]
      rw [this]; ring
    have hpos : 0 ≤ L * Real.sqrt L := by positivity
    have := mul_le_mul_of_nonneg_right this hpos
    nlinarith
  · filter_upwards [hev] with n hn
    rw [hn.2]

end MaoLowDegree.Counterexample.MainGlue

open MaoLowDegree.Counterexample in
theorem solution :
    (∀ r : ℕ, 3 ≤ r →
      ∃ c εᵣ : ℝ, 0 < c ∧ 0 < εᵣ ∧ εᵣ < 1 ∧
      ∃ P : GraphFamily, ∃ A : BitProgram,
        (∀ n : ℕ, PermutationInvariant (P n)) ∧
        (∀ᶠ n : ℕ in atTop,
          MarginalUniform (P n) (degreeThreshold r c n) ∧
          advantage (P n) (degreeThreshold r c n) = 0) ∧
        QuadraticTest A ∧
        (∀ ε : Rate, ε.val ≤ εᵣ → StronglyDistinguishes A (fun n => noise ε (P n))) ∧
        ExactAdviceSampler r P) ∧
      ¬ PolynomialTimeLowDegreeConjecture :=
  ⟨MaoLowDegree.Counterexample.MainGlue.part1, MaoLowDegree.Counterexample.MainGlue.part2⟩
