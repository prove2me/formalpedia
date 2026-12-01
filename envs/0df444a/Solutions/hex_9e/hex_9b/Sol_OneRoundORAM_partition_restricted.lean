-- Prove2me | solution 1 for OneRoundORAM.partition_restricted
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T21:37:22.830358+00:00
-- url     : https://prove2.me/submissions/2fdc8a20-13ca-4f35-9860-124361eca430

import Mathlib
import Definitions.hex_80.hex_59.Def_OneRoundORAM


namespace OneRoundORAM
open Classical

section Base
variable {k : ℕ} {B₁ B₂ St R : Type} {N₁ N₂ : ℕ}

theorem runFrom_append (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l₁ l₂ : List (Op N₁ B₁)) :
    O.runFrom ω c (l₁ ++ l₂) = O.runFrom ω c l₁ ++ O.runFrom ω (O.configAfter ω c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons op l ih => simp [Scheme.runFrom, Scheme.configAfter, ih]

theorem configAfter_append (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l₁ l₂ : List (Op N₁ B₁)) :
    O.configAfter ω c (l₁ ++ l₂) = O.configAfter ω (O.configAfter ω c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons op l ih => simp [Scheme.configAfter, ih]

theorem length_runFrom (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l : List (Op N₁ B₁)) : (O.runFrom ω c l).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons op l ih => simp [Scheme.runFrom, ih]

theorem runFrom_getD (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l₁ : List (Op N₁ B₁)) (op : Op N₁ B₁) (l₂ : List (Op N₁ B₁)) (d) :
    (O.runFrom ω c (l₁ ++ op :: l₂)).getD l₁.length d =
      (O.step ω (O.configAfter ω c l₁) op).1 := by
  rw [runFrom_append, List.getD_append_right _ _ _ _ (by rw [length_runFrom])]
  simp [length_runFrom, Scheme.runFrom]

theorem mem_runFrom_reads (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l : List (Op N₁ B₁)) (P : List (Fin N₂) → Prop)
    (hP : ∀ M op st, P (O.reads M op st ω)) :
    ∀ e ∈ O.runFrom ω c l, P e.2.1 := by
  induction l generalizing c with
  | nil => simp [Scheme.runFrom]
  | cons op l ih =>
    intro e he
    simp only [Scheme.runFrom, List.mem_cons] at he
    rcases he with rfl | he
    · exact hP _ _ _
    · exact ih _ e he

/-- Ideal memory after a list of operations. -/
def idealAfter : (Fin N₁ → Option B₁) → List (Op N₁ B₁) → (Fin N₁ → Option B₁)
  | M, [] => M
  | M, op :: ops => idealAfter
      (match op with
        | .rd _ => M
        | .wr a d => Function.update M a (some d)) ops

theorem not_fails_append (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (M : Fin N₁ → Option B₁) (l₁ l₂ : List (Op N₁ B₁))
    (h : ¬ O.failsFrom ω c M (l₁ ++ l₂)) :
    ¬ O.failsFrom ω (O.configAfter ω c l₁) (idealAfter M l₁) l₂ := by
  induction l₁ generalizing c M with
  | nil => simpa [Scheme.configAfter, idealAfter] using h
  | cons op l ih =>
    apply ih
    intro h'
    apply h
    simp only [List.cons_append, Scheme.failsFrom]
    right
    cases op <;> exact h'

theorem not_fails_rd (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (M : Fin N₁ → Option B₁) (a : Fin N₁) (l : List (Op N₁ B₁))
    (h : ¬ O.failsFrom ω c M (.rd a :: l)) :
    (O.step ω c (.rd a)).1.1 = M a := by
  by_contra h'
  exact h (Or.inl h')

theorem idealAfter_writes (b : Fin N₁ → B₁) (M : Fin N₁ → Option B₁) (l : List (Fin N₁))
    (x : Fin N₁) :
    idealAfter M (l.map (fun i => Op.wr i (b i))) x = if x ∈ l then some (b x) else M x := by
  induction l generalizing M with
  | nil => simp [idealAfter]
  | cons i l ih =>
    simp only [List.map_cons, idealAfter, ih, List.mem_cons]
    by_cases hx : x ∈ l
    · simp [hx]
    · by_cases hxi : x = i
      · subst hxi; simp [hx]
      · simp [hx, hxi]

theorem idealAfter_rds (M : Fin N₁ → Option B₁) (l : List (Op N₁ B₁))
    (hl : ∀ op ∈ l, ∃ a, op = Op.rd a) : idealAfter M l = M := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    obtain ⟨a, rfl⟩ := hl op (by simp)
    simp only [idealAfter]
    exact ih (fun o ho => hl o (by simp [ho]))

theorem prob_eq_zero {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) (h : prob P = 0) :
    ∀ ω, ¬ P ω := by
  intro ω hω
  unfold prob at h
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · have : (Finset.univ.filter P).card = 0 := by exact_mod_cast h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ ω) hω
  · exact hc h

theorem prob_eq_card {Ω : Type} [Fintype Ω] [Nonempty Ω] (P Q : Ω → Prop)
    (h : prob P = prob Q) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  unfold prob at h
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_left_inj' hc] at h
  exact_mod_cast h

end Base

section Balls
variable {k : ℕ} {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}

theorem ballCount_pos_iff (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁) :
    0 < ballCount c β ↔
      (∃ q, c.mem q = some (Sum.inl β)) ∨ ∃ j, c.st.2 j = some β := by
  unfold ballCount
  rw [Nat.add_pos_iff_pos_or_pos, Finset.card_pos, Finset.card_pos]
  simp [Finset.Nonempty]

theorem two_le_ballCount_of (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁)
    (q x : Fin N₂) (hq : c.mem q = some (Sum.inl β)) (hx : c.mem x = some (Sum.inl β))
    (hne : q ≠ x) : 2 ≤ ballCount c β := by
  unfold ballCount
  have : 2 ≤ (Finset.univ.filter (fun i => c.mem i = some (Sum.inl β))).card := by
    have hsub : ({q, x} : Finset (Fin N₂)) ⊆ Finset.univ.filter (fun i => c.mem i = some (Sum.inl β)) := by
      intro y hy; simp at hy; rcases hy with rfl | rfl <;> simp [hq, hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this; exact this
  omega

theorem two_le_ballCount_of' (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁)
    (q : Fin N₂) (j : Fin r) (hq : c.mem q = some (Sum.inl β)) (hj : c.st.2 j = some β) :
    2 ≤ ballCount c β := by
  unfold ballCount
  have h1 : 0 < (Finset.univ.filter (fun i => c.mem i = some (Sum.inl β))).card :=
    Finset.card_pos.2 ⟨q, by simp [hq]⟩
  have h2 : 0 < (Finset.univ.filter (fun j => c.st.2 j = some β)).card :=
    Finset.card_pos.2 ⟨j, by simp [hj]⟩
  omega

theorem ballCount_init (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (β : B₁) : ballCount O.initConfig β = 0 := by
  unfold ballCount
  simp [Scheme.initConfig, hbb.1]

theorem ballCount_configAfter_le (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (β : B₁) (c) (l : List (Op N₁ B₁)) :
    ballCount (O.configAfter ω c l) β ≤ ballCount c β + l.countP (fun op => op.ball = some β) := by
  induction l generalizing c with
  | nil => simp [Scheme.configAfter]
  | cons op l ih =>
    simp only [Scheme.configAfter, List.countP_cons]
    have h1 := ih (O.step ω c op).2
    have h2 := (hbb.2 ω c op).1 β
    by_cases hh : op.ball = some β
    · simp only [hh, if_true, decide_true] at h2 ⊢; omega
    · simp only [hh, if_false, decide_false] at h2 ⊢; omega

end Balls

end OneRoundORAM


namespace OneRoundORAM
open Classical

section Static
variable {k : ℕ} {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)

theorem step_rd_mem (hst : O.IsStatic) (ω : R) (c) (a : Fin N₁) :
    (O.step ω c (.rd a)).2.mem = c.mem := by
  simp only [Scheme.step]; exact hst c.mem a c.st ω

theorem configAfter_rds (hbb : O.IsBallsInBins) (hst : O.IsStatic) (ω : R) (c)
    (L : List (Op N₁ B₁)) (hL : ∀ op ∈ L, ∃ a, op = Op.rd a) :
    (O.configAfter ω c L).mem = c.mem ∧
      ∀ β, ballCount (O.configAfter ω c L) β ≤ ballCount c β := by
  induction L generalizing c with
  | nil => simp [Scheme.configAfter]
  | cons op l ih =>
    obtain ⟨a, rfl⟩ := hL op (by simp)
    obtain ⟨h1, h2⟩ := ih (O.step ω c (.rd a)).2 (fun o ho => hL o (by simp [ho]))
    refine ⟨?_, fun β => ?_⟩
    · simp only [Scheme.configAfter]; rw [h1, step_rd_mem O hst]
    · simp only [Scheme.configAfter]
      refine (h2 β).trans ?_
      have := (hbb.2 ω c (.rd a)).1 β
      simpa [Op.ball] using this

theorem hit (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (a : Fin N₁) (β : B₁) (q : Fin N₂) (hq : c.mem q = some (Sum.inl β))
    (h1 : ballCount c β ≤ 1) (hout : (O.step ω c (.rd a)).1.1 = some β) :
    q ∈ O.reads c.mem (.rd a) c.st ω := by
  rcases (hbb.2 ω c (.rd a)).2 β hout with h | ⟨j, hj⟩
  · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
    by_contra hqx
    have hne : q ≠ x := fun e => hqx (e ▸ hx)
    have := two_le_ballCount_of c β q x hq hxe hne; omega
  · have := two_le_ballCount_of' c β q j hq hj; omega

theorem present (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (a : Fin N₁) (β : B₁) (hout : (O.step ω c (.rd a)).1.1 = some β) :
    0 < ballCount c β := by
  rw [ballCount_pos_iff]
  rcases (hbb.2 ω c (.rd a)).2 β hout with h | h
  · obtain ⟨x, -, hxe⟩ := List.mem_map.1 h; exact Or.inl ⟨x, hxe⟩
  · exact Or.inr h

end Static

theorem countP_le_one {α : Type} (p : α → Bool) (l : List α) (hl : l.Nodup)
    (hp : ∀ x ∈ l, ∀ y ∈ l, p x → p y → x = y) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons]
    by_cases hx : p x
    · have : l.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hpy
        have := hp x (by simp) y (by simp [hy]) hx hpy
        exact hl.1 (this ▸ hy)
      simp [this, hx]
    · have := ih hl.2 (fun a ha b hb => hp a (by simp [ha]) b (by simp [hb]))
      simp [hx, this]

theorem trans_getD {k : ℕ} {B₁ B₂ St R : Type} {N₁ N₂ : ℕ} (O : Scheme k B₁ B₂ St R N₁ N₂)
    (ω : R) (l₁ : List (Op N₁ B₁)) (op : Op N₁ B₁) (l₂ : List (Op N₁ B₁)) (n : ℕ)
    (hn : l₁.length = n) :
    ((O.transcript ω (l₁ ++ op :: l₂)).getD n ([], [])).1 =
      O.reads (O.configAfter ω O.initConfig l₁).mem op (O.configAfter ω O.initConfig l₁).st ω := by
  subst hn
  unfold Scheme.transcript
  have : (([] : List (Fin N₂)), ([] : List (Fin N₂))) =
      (fun e : Option B₁ × List (Fin N₂) × List (Fin N₂) => e.2) (none, [], []) := rfl
  rw [this, List.getD_map, runFrom_getD]
  rfl

theorem idealAfter_append {N₁ : ℕ} {B₁ : Type} (M : Fin N₁ → Option B₁) (l₁ l₂ : List (Op N₁ B₁)) :
    idealAfter M (l₁ ++ l₂) = idealAfter (idealAfter M l₁) l₂ := by
  induction l₁ generalizing M with
  | nil => rfl
  | cons op l ih => simp only [List.cons_append, idealAfter]; exact ih _

theorem arith (N p r T s : ℕ) (h : T * N ≤ p * N + T * r + p * s) (hs : s * 2 + T = T * T)
    (hTN : T * T ≤ N) (hT : 1 ≤ T) : T ≤ 2 * p + r := by
  by_contra hc
  have hc : 2 * p + r < T := Nat.lt_of_not_le hc
  have hN : 1 ≤ N := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hTN
  zify at *
  have hX : (0:ℤ) < 2*T*T - 3*p*T - 2*r + p := by nlinarith
  have hY : (0:ℤ) ≤ ((N:ℤ) - T*T) * (2*r + p*(T-1)) := by
    apply mul_nonneg <;> nlinarith
  have hZ : (0:ℤ) < N * (2*T*T - 3*p*T - 2*r + p) := by positivity
  nlinarith

end OneRoundORAM


namespace OneRoundORAM
open Classical

section OneRound
variable {B₁ B₂ St R : Type} {N₁ N₂ : ℕ}

theorem reads_one (O : Scheme 1 B₁ B₂ St R N₁ N₂) (M : Fin N₂ → Option B₂) (op : Op N₁ B₁)
    (st : St) (ω : R) : O.reads M op st ω = O.access 0 [] op st ω := by
  simp [Scheme.reads, List.finRange_succ]

theorem applyWrites_congr (M M' : Fin N₂ → Option B₂) (w : List (Fin N₂ × B₂)) (y : Fin N₂)
    (h : M y = M' y) : applyWrites M w y = applyWrites M' w y := by
  induction w generalizing M M' with
  | nil => simpa [applyWrites] using h
  | cons x w ih =>
    unfold applyWrites at *
    simp only [List.foldl_cons]
    apply ih
    by_cases hy : y = x.1
    · subst hy; simp
    · simp [Function.update_of_ne hy, h]

theorem configAfter_take_succ {k : ℕ} (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R)
    (c : Config St B₂ N₂) (L : List (Op N₁ B₁)) (n : ℕ) (hn : n < L.length) :
    O.configAfter ω c (L.take (n + 1)) = (O.step ω (O.configAfter ω c (L.take n)) L[n]).2 := by
  rw [List.take_succ_eq_append_getElem hn, configAfter_append]; rfl

end OneRound

section Stay
variable {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}

/-- `β` can only be at cell `x`: nowhere else in memory, and in no register. -/
def OnlyAt (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁) (x : Fin N₂) : Prop :=
  (∀ y, y ≠ x → c.mem y ≠ some (Sum.inl β)) ∧ (∀ j, c.st.2 j ≠ some β)

theorem onlyAt_of_le_one (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁) (x : Fin N₂)
    (hx : c.mem x = some (Sum.inl β)) (h1 : ballCount c β ≤ 1) : OnlyAt c β x := by
  refine ⟨fun y hy hyb => ?_, fun j hj => ?_⟩
  · have := two_le_ballCount_of c β x y hx hyb (Ne.symm hy); omega
  · have := two_le_ballCount_of' c β x j hx hj; omega

theorem ballCount_zero_of_onlyAt (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁)
    (x : Fin N₂) (h : OnlyAt c β x) (hx : c.mem x ≠ some (Sum.inl β)) : ballCount c β = 0 := by
  by_contra h0
  have hpos : 0 < ballCount c β := Nat.pos_of_ne_zero h0
  rw [ballCount_pos_iff] at hpos
  rcases hpos with ⟨q, hq⟩ | ⟨j, hj⟩
  · by_cases hqx : q = x
    · subst hqx; exact hx hq
    · exact h.1 q hqx hq
  · exact h.2 j hj

theorem onlyAt_of_ballCount_zero (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁)
    (x : Fin N₂) (h : ballCount c β = 0) : OnlyAt c β x := by
  have : ¬ (0 < ballCount c β) := by omega
  rw [ballCount_pos_iff] at this
  push Not at this
  exact ⟨fun y _ => this.1 y, this.2⟩

/-- No teleportation: a ball sitting in an unread cell either stays there or vanishes. -/
theorem onlyAt_step (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (op : Op N₁ B₁) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x)
    (hxr : x ∉ O.reads c.mem op c.st ω) (hop : op.ball ≠ some β) :
    OnlyAt (O.step ω c op).2 β x := by
  by_cases hx : c.mem x = some (Sum.inl β)
  · -- counterfactual configuration with cell `x` emptied
    set c₀ : Config (BState m r B₁) (BBlock B₁ w₂) N₂ := ⟨c.st, Function.update c.mem x none⟩
    have h0 : ballCount c₀ β = 0 := by
      apply ballCount_zero_of_onlyAt c₀ β x
      · refine ⟨fun y hy => ?_, h.2⟩
        simp only [c₀, Function.update_of_ne hy]; exact h.1 y hy
      · simp [c₀]
    have hreads : O.reads c₀.mem op c₀.st ω = O.reads c.mem op c.st ω := by
      rw [reads_one, reads_one]
    have hdr : (O.reads c.mem op c.st ω).map c₀.mem = (O.reads c.mem op c.st ω).map c.mem := by
      apply List.map_congr_left
      intro y hy
      have hyx : y ≠ x := fun e => hxr (e ▸ hy)
      simp [c₀, Function.update_of_ne hyx]
    have hstep := (hbb.2 ω c₀ op).1 β
    rw [h0] at hstep
    simp only [hop, if_false, add_zero, Nat.le_zero] at hstep
    have hz := onlyAt_of_ballCount_zero _ β x hstep
    have e1 : (O.step ω c₀ op).2.st = (O.step ω c op).2.st := by
      simp only [Scheme.step]; rw [hreads, hdr]
    have e2 : ∀ y, y ≠ x → (O.step ω c₀ op).2.mem y = (O.step ω c op).2.mem y := by
      intro y hy
      simp only [Scheme.step]; rw [hreads, hdr]
      apply applyWrites_congr
      simp [c₀, Function.update_of_ne hy]
    refine ⟨fun y hy => ?_, fun j => ?_⟩
    · rw [← e2 y hy]; exact hz.1 y hy
    · rw [← e1]; exact hz.2 j
  · have h0 := ballCount_zero_of_onlyAt c β x h hx
    have hstep := (hbb.2 ω c op).1 β
    rw [h0] at hstep
    simp only [hop, if_false, add_zero, Nat.le_zero] at hstep
    exact onlyAt_of_ballCount_zero _ β x hstep

/-- Iterated no-teleportation along a prefix of a list of operations. -/
theorem onlyAt_run (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (L : List (Op N₁ B₁)) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x)
    (hball : ∀ op ∈ L, op.ball ≠ some β) :
    ∀ n (hn : n ≤ L.length),
      (∀ i (hi : i < n), x ∉ O.reads (O.configAfter ω c (L.take i)).mem (L[i]'(by omega))
          (O.configAfter ω c (L.take i)).st ω) →
      OnlyAt (O.configAfter ω c (L.take n)) β x := by
  intro n
  induction n with
  | zero => intro _ _; simpa [Scheme.configAfter] using h
  | succ n ih =>
    intro hn hx
    rw [configAfter_take_succ O ω c L n (by omega)]
    apply onlyAt_step O hbb ω _ _ β x
    · exact ih (by omega) (fun i hi => hx i (by omega))
    · exact hx n (by omega)
    · exact hball _ (List.getElem_mem _)

/-- If the ball can only be at `x` and a read returns it, then `x` is read. -/
theorem read_of_onlyAt (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (a : Fin N₁) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x)
    (hout : (O.step ω c (.rd a)).1.1 = some β) :
    c.mem x = some (Sum.inl β) ∧ x ∈ O.reads c.mem (.rd a) c.st ω := by
  have hpos := present O hbb ω c a β hout
  have hx : c.mem x = some (Sum.inl β) := by
    by_contra hx
    have := ballCount_zero_of_onlyAt c β x h hx; omega
  refine ⟨hx, hit O hbb ω c a β x hx ?_ hout⟩
  unfold ballCount
  have h1 : (Finset.univ.filter (fun i => c.mem i = some (Sum.inl β))) ⊆ {x} := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    by_contra hyx
    exact h.1 y (by simpa using hyx) hy
  have h2 : (Finset.univ.filter (fun j => c.st.2 j = some β)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro j _; exact h.2 j
  have := Finset.card_le_card h1
  rw [h2]; simp only [Finset.card_singleton, Finset.card_empty] at this ⊢; omega

end Stay

end OneRoundORAM


namespace OneRoundORAM

section Counting

/-- Re-randomizing one coordinate: `(J, x) ↦ (update J t x, J t)` is a bijection. -/
theorem sum_update_coord {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (t : ι) (g : (ι → α) → ℕ) :
    ∑ J : ι → α, ∑ x : α, g (Function.update J t x) = Fintype.card α * ∑ J, g J := by
  let e : (ι → α) × α ≃ (ι → α) × α :=
    { toFun := fun p => (Function.update p.1 t p.2, p.1 t)
      invFun := fun p => (Function.update p.1 t p.2, p.1 t)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv e (fun p => g (Function.update p.1 t p.2)) (fun q => g q.1)
    (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum, mul_comm]

/-- Averaging over one coordinate for a function insensitive to that coordinate. -/
theorem sum_coord {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (t : ι) (f : (ι → α) → α → ℕ) (hf : ∀ J y x, f (Function.update J t y) x = f J x) :
    Fintype.card α * ∑ J : ι → α, f J (J t) = ∑ J : ι → α, ∑ x, f J x := by
  rw [← sum_update_coord t (fun J => f J (J t))]
  apply Finset.sum_congr rfl; intro J _
  apply Finset.sum_congr rfl; intro x _
  simp [hf]

/-- Exponential moment of the number of hits of a fixed set. -/
theorem sum_two_pow_hits {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (S : Finset α) :
    ∑ J : ι → α, 2 ^ (Finset.univ.filter (fun t => J t ∈ S)).card =
      (Fintype.card α + S.card) ^ Fintype.card ι := by
  have h1 : ∀ J : ι → α, 2 ^ (Finset.univ.filter (fun t => J t ∈ S)).card =
      ∏ t, (if J t ∈ S then 2 else 1) := by
    intro J
    rw [Finset.prod_ite]; simp
  simp_rw [h1]
  rw [(Fintype.prod_sum (fun (_ : ι) (x : α) => if x ∈ S then 2 else 1)).symm]
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  have h2 : ∀ x : α, (if x ∈ S then 2 else 1) = 1 + (if x ∈ S then 1 else 0) := by
    intro x; split_ifs <;> rfl
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_boole]
  simp

/-- Markov's inequality in counting form. -/
theorem card_le_pow_markov {Ω : Type} [Fintype Ω] (f : Ω → ℕ) (u : ℕ) :
    (Finset.univ.filter (fun ω => u ≤ f ω)).card * 2 ^ u ≤ ∑ ω, 2 ^ f ω := by
  calc (Finset.univ.filter (fun ω => u ≤ f ω)).card * 2 ^ u
      = ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ f ω), 2 ^ u := by simp
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ f ω), 2 ^ f ω := by
        apply Finset.sum_le_sum; intro ω hω
        simp only [Finset.mem_filter] at hω
        exact Nat.pow_le_pow_right (by norm_num) hω.2
    _ ≤ ∑ ω, 2 ^ f ω := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Counting items that are each witnessed by a distinct element of `U`. -/
theorem card_witness_le {α Y : Type} [Fintype α] (U : Finset Y) (P : Y → α → Prop)
    [DecidablePred (fun i => ∃ y ∈ U, P y i)]
    (hP : ∀ y i i', P y i → P y i' → i = i') :
    (Finset.univ.filter (fun i => ∃ y ∈ U, P y i)).card ≤ U.card := by
  classical
  have hsub : Finset.univ.filter (fun i => ∃ y ∈ U, P y i) ⊆
      U.biUnion (fun y => Finset.univ.filter (fun i => P y i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨y, hy, hPy⟩ := hi
    exact Finset.mem_biUnion.2 ⟨y, hy, by simp [hPy]⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ y ∈ U, (Finset.univ.filter (fun i => P y i)).card ≤ ∑ y ∈ U, 1 := by
        apply Finset.sum_le_sum; intro y _
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact hP y a b ha.2 hb.2
    _ = U.card := by simp

end Counting

end OneRoundORAM


namespace OneRoundORAM
open Classical

theorem list_split_at {α : Type} (L : List α) (n : ℕ) (hn : n < L.length) :
    L = L.take n ++ L[n] :: L.drop (n + 1) := by
  conv_lhs => rw [← List.take_append_drop n L]
  rw [List.getElem_cons_drop]

theorem list_split_app {α : Type} (L : List α) (n : ℕ) (hn : n < L.length) (L' : List α) :
    L ++ L' = L.take n ++ L[n] :: (L.drop (n + 1) ++ L') := by
  calc L ++ L' = (L.take n ++ L.drop n) ++ L' := by rw [List.take_append_drop]
    _ = _ := by rw [← List.getElem_cons_drop (h := hn), List.append_assoc, List.cons_append]

section Attack
variable {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}
variable (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁) {T : ℕ}

/-- First stage: write ball `b i` to address `i`, for all `i`. -/
def Wops : List (Op N₁ B₁) := (List.finRange N₁).map (fun i => Op.wr i (b i))

/-- Second stage: read the addresses `J 0, …, J (T-1)`. -/
def JL (J : Fin T → Fin N₁) : List (Op N₁ B₁) := List.ofFn (fun k => Op.rd (J k))

/-- Configuration after the first stage. -/
def cfgW (ω : R) : Config (BState m r B₁) (BBlock B₁ w₂) N₂ :=
  O.configAfter ω O.initConfig (Wops b)

/-- Configuration after the first stage and `n` reads of the second stage. -/
def cfg (ω : R) (J : Fin T → Fin N₁) (n : ℕ) : Config (BState m r B₁) (BBlock B₁ w₂) N₂ :=
  O.configAfter ω (cfgW O b ω) ((JL (B₁ := B₁) J).take n)

/-- Physical reads of the `k`-th read of the second stage. -/
def rds (ω : R) (J : Fin T → Fin N₁) (k : Fin T) : List (Fin N₂) :=
  O.access 0 [] (.rd (J k)) (cfg O b ω J k).st ω

/-- State at the end of the second stage. -/
def stT (ω : R) (J : Fin T → Fin N₁) : BState m r B₁ := (cfg O b ω J T).st

/-- Addresses whose ball sits in a cell after the first stage that a read of that address
from state `st` would not touch. -/
noncomputable def Sset (ω : R) (st : BState m r B₁) : Finset (Fin N₁) :=
  Finset.univ.filter (fun j => ∃ x, (cfgW O b ω).mem x = some (Sum.inl (b j)) ∧
    x ∉ O.access 0 [] (.rd j) st ω)

/-- Reads of the `n`-th operation after the first stage, extracted from a transcript. -/
def Rk (N₁ : ℕ) {N₂ : ℕ} (tr : List (List (Fin N₂) × List (Fin N₂))) (n : ℕ) : List (Fin N₂) :=
  (tr.getD (N₁ + n) ([], [])).1

/-- The adversary's guess: `1` unless the final read hits a cell first touched by read `t`. -/
def guessT (N₁ T t : ℕ) {N₂ : ℕ} (tr : List (List (Fin N₂) × List (Fin N₂))) : Prop :=
  ¬ ∃ a ∈ Rk N₁ tr T, a ∈ Rk N₁ tr t ∧ ∀ k < t, a ∉ Rk N₁ tr k

theorem length_Wops : (Wops (N₁ := N₁) b).length = N₁ := by simp [Wops]

theorem length_JL (J : Fin T → Fin N₁) : (JL (B₁ := B₁) J).length = T := by simp [JL]

theorem JL_getElem (J : Fin T → Fin N₁) (i : ℕ) (hi : i < (JL (B₁ := B₁) J).length) :
    (JL (B₁ := B₁) J)[i] = Op.rd (J ⟨i, by simpa [length_JL] using hi⟩) := by
  simp [JL]

theorem JL_rd (J : Fin T → Fin N₁) : ∀ op ∈ JL (B₁ := B₁) J, ∃ a, op = Op.rd a := by
  intro op hop
  simp only [JL, List.mem_ofFn] at hop
  obtain ⟨k, rfl⟩ := hop
  exact ⟨J k, rfl⟩

theorem cfg_eq (ω : R) (J : Fin T → Fin N₁) (n : ℕ) :
    cfg O b ω J n = O.configAfter ω O.initConfig (Wops b ++ (JL (B₁ := B₁) J).take n) := by
  rw [configAfter_append]; rfl

theorem Rk_lt (ω : R) (J : Fin T → Fin N₁) (op : Op N₁ B₁) (k : Fin T) :
    Rk N₁ (O.transcript ω (Wops b ++ JL J ++ [op])) k = rds O b ω J k := by
  have hk : (k : ℕ) < (JL (B₁ := B₁) J).length := by simp [length_JL]
  have hsplit : Wops b ++ JL J ++ [op] =
      (Wops b ++ (JL J).take k) ++ (JL J)[(k : ℕ)] :: ((JL J).drop (k + 1) ++ [op]) := by
    rw [List.append_assoc, List.append_assoc, list_split_app _ k hk]
  unfold Rk
  rw [hsplit, trans_getD O ω _ _ _ _ (by simp [length_Wops]; omega)]
  rw [reads_one, JL_getElem, ← cfg_eq]
  rfl

theorem Rk_T (ω : R) (J : Fin T → Fin N₁) (op : Op N₁ B₁) :
    Rk N₁ (O.transcript ω (Wops b ++ JL J ++ [op])) T = O.access 0 [] op (stT O b ω J) ω := by
  unfold Rk
  rw [trans_getD O ω (Wops b ++ JL J) op [] _ (by simp [length_Wops, length_JL])]
  rw [reads_one, stT, cfg_eq, List.take_of_length_le (by simp [length_JL])]

theorem Rk_length (p : ℕ) (hp : O.WorstCaseOverhead p) (ω : R) (L : List (Op N₁ B₁)) (n : ℕ) :
    (Rk N₁ (O.transcript ω L) n).length ≤ p := by
  unfold Rk Scheme.transcript
  rw [List.getD_eq_getElem?_getD]
  cases h : ((O.runFrom ω O.initConfig L).map (·.2))[N₁ + n]? with
  | none => simp
  | some e =>
    simp only [Option.getD_some]
    have he : e ∈ (O.runFrom ω O.initConfig L).map (·.2) := List.mem_of_getElem? h
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact mem_runFrom_reads O ω _ L (fun l => l.length ≤ p) (fun M op st => hp.1 M op st ω) e' he'

variable {b}

theorem ballCount_cfgW_le (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (i : Fin N₁) : ballCount (cfgW O b ω) (b i) ≤ 1 := by
  have h := ballCount_configAfter_le O hbb ω (b i) O.initConfig (Wops b)
  rw [ballCount_init O hbb] at h
  refine h.trans ?_
  simp only [zero_add]
  apply countP_le_one
  · unfold Wops
    apply List.Nodup.map _ (List.nodup_finRange N₁)
    intro x y hxy; simp only [Op.wr.injEq] at hxy; exact hxy.1
  · intro x hx y hy hpx hpy
    simp only [Wops, List.mem_map] at hx hy
    obtain ⟨i₁, -, rfl⟩ := hx
    obtain ⟨i₂, -, rfl⟩ := hy
    simp only [Op.ball, decide_eq_true_eq, Option.some.injEq] at hpx hpy
    rw [hb (hpx.trans hpy.symm)]

theorem ideal_W (L : List (Op N₁ B₁)) (hL : ∀ op ∈ L, ∃ a, op = Op.rd a) (a : Fin N₁) :
    idealAfter (fun _ => none) (Wops b ++ L) a = some (b a) := by
  rw [idealAfter_append, idealAfter_rds _ L hL, Wops, idealAfter_writes]
  simp

theorem out_of_not_fails (ω : R) (L₁ L₂ : List (Op N₁ B₁)) (hL : ∀ op ∈ L₁, ∃ a, op = Op.rd a)
    (a : Fin N₁) (h : ¬ O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ L₁ ++ Op.rd a :: L₂)) :
    (O.step ω (O.configAfter ω O.initConfig (Wops b ++ L₁)) (.rd a)).1.1 = some (b a) := by
  have h2 := not_fails_append O ω _ _ _ _ h
  rw [not_fails_rd O ω _ _ a _ h2]
  exact ideal_W L₁ hL a

theorem ballCount_cfg_le (hbb : O.IsBallsInBins) (ω : R) (J : Fin T → Fin N₁) (n : ℕ) (β : B₁) :
    ballCount (cfg O b ω J n) β ≤ ballCount (cfgW O b ω) β := by
  have h := ballCount_configAfter_le O hbb ω β (cfgW O b ω) ((JL (B₁ := B₁) J).take n)
  have h0 : ((JL (B₁ := B₁) J).take n).countP (fun op => op.ball = some β) = 0 := by
    rw [List.countP_eq_zero]
    intro op hop
    obtain ⟨a, rfl⟩ := JL_rd J op (List.mem_of_mem_take hop)
    simp [Op.ball]
  rw [h0] at h; exact h

/-- If the ball of address `j` sits at `x` after the first stage and `x` is not read during
the first `n` reads, then the ball can only be at `x` after them. -/
theorem onlyAt_cfg (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (J : Fin T → Fin N₁) (j : Fin N₁) (x : Fin N₂)
    (hx : (cfgW O b ω).mem x = some (Sum.inl (b j))) (n : ℕ) (hn : n ≤ T)
    (hr : ∀ k : Fin T, (k : ℕ) < n → x ∉ rds O b ω J k) :
    OnlyAt (cfg O b ω J n) (b j) x := by
  have h0 := onlyAt_of_le_one _ _ _ hx (ballCount_cfgW_le O hbb hb ω j)
  have := onlyAt_run O hbb ω (cfgW O b ω) (JL (B₁ := B₁) J) (b j) x h0
    (fun op hop => by obtain ⟨a, rfl⟩ := JL_rd J op hop; simp [Op.ball])
    n (by simp [length_JL]; omega)
    (fun i hi => by
      have hiT : i < T := by omega
      have := hr ⟨i, hiT⟩ hi
      rw [reads_one, JL_getElem]
      exact this)
  exact this

/-- Left world: if the adversary outputs `1`, one of four bad events happened. -/
theorem left_bad (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (J : Fin T → Fin N₁) (t : Fin T)
    (hg : guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd (J t)]))) :
    O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd (J t)]) ∨
    (∃ j, (cfgW O b ω).st.2 j = some (b (J t))) ∨
    (∃ x, (cfgW O b ω).mem x = some (Sum.inl (b (J t))) ∧
        ∃ k : Fin T, k < t ∧ x ∈ rds O b ω J k) ∨
    J t ∈ Sset O b ω (stT O b ω J) := by
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  have ht : (t : ℕ) < (JL (B₁ := B₁) J).length := by simp [length_JL]
  -- the `t`-th read returns the right ball
  have hsplit : Wops b ++ JL J ++ [Op.rd (J t)] =
      Wops b ++ (JL J).take t ++ Op.rd (J t) :: ((JL J).drop (t + 1) ++ [Op.rd (J t)]) := by
    rw [List.append_assoc, List.append_assoc, list_split_app _ t ht, JL_getElem]
  rw [hsplit] at h1
  have hout := out_of_not_fails O ω _ _ (fun op hop => JL_rd J op (List.mem_of_mem_take hop)) _ h1
  rw [← cfg_eq] at hout
  have hpos := present O hbb ω _ _ _ hout
  have hposW := lt_of_lt_of_le hpos (ballCount_cfg_le O hbb ω J t _)
  rw [ballCount_pos_iff] at hposW
  rcases hposW with ⟨x, hx⟩ | ⟨j, hj⟩
  swap; · exact h2 j hj
  have hnot : ∀ k : Fin T, (k : ℕ) < t → x ∉ rds O b ω J k :=
    fun k hk hxk => h3 x hx k hk hxk
  have honly := onlyAt_cfg O hbb hb ω J (J t) x hx t (by omega) hnot
  obtain ⟨-, hxt⟩ := read_of_onlyAt O hbb ω _ _ _ x honly hout
  have hxT : x ∈ O.access 0 [] (.rd (J t)) (stT O b ω J) ω := by
    by_contra hc
    exact h4 (by simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x, hx, hc⟩)
  apply hg
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [Rk_T]; exact hxT
  · rw [show ((t : ℕ)) = ((t : Fin T) : ℕ) from rfl, Rk_lt]
    rw [reads_one] at hxt; exact hxt
  · intro k hk
    rw [show k = ((⟨k, by omega⟩ : Fin T) : ℕ) from rfl, Rk_lt]
    exact hnot ⟨k, by omega⟩ hk

/-- Addresses in `Sset` at the end of the second stage were read in the second stage or make
the scheme err. -/
theorem Sset_bad (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (J : Fin T → Fin N₁) (j : Fin N₁) (hj : j ∈ Sset O b ω (stT O b ω J)) :
    (∃ x, (cfgW O b ω).mem x = some (Sum.inl (b j)) ∧ ∃ k : Fin T, x ∈ rds O b ω J k) ∨
    O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]) := by
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨x, hx, hxn⟩ := hj
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have honly := onlyAt_cfg O hbb hb ω J j x hx T le_rfl (fun k _ hk => h1 x hx k hk)
  have hout := out_of_not_fails O ω (JL J) [] (JL_rd J) j h2
  rw [← List.take_of_length_le (l := JL (B₁ := B₁) J) (i := T) (by simp [length_JL]),
    ← cfg_eq] at hout
  obtain ⟨-, hxr⟩ := read_of_onlyAt O hbb ω _ _ _ x honly hout
  rw [reads_one] at hxr
  exact hxn hxr

end Attack

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

/-- Right world: the guess is `0` for at most `p` choices of `t`. -/
theorem card_not_guess_le {N₂ : ℕ} (N₁ T p : ℕ) (tr : List (List (Fin N₂) × List (Fin N₂)))
    (hlen : (Rk N₁ tr T).length ≤ p) :
    (Finset.univ.filter (fun t : Fin T => ¬ guessT N₁ T t tr)).card ≤ p := by
  have heq : Finset.univ.filter (fun t : Fin T => ¬ guessT N₁ T t tr) =
      Finset.univ.filter (fun t : Fin T => ∃ a ∈ (Rk N₁ tr T).toFinset,
        a ∈ Rk N₁ tr t ∧ ∀ k < (t : ℕ), a ∉ Rk N₁ tr k) := by
    ext t; simp [guessT]
  rw [heq]
  have hw := card_witness_le (Rk N₁ tr T).toFinset
    (fun a (t : Fin T) => a ∈ Rk N₁ tr t ∧ ∀ k < (t : ℕ), a ∉ Rk N₁ tr k) ?_
  · exact hw.trans ((List.toFinset_card_le _).trans hlen)
  intro a t t' h h'
  rcases lt_trichotomy (t : ℕ) t' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 t hlt)
  · exact Fin.ext heq
  · exact absurd h'.1 (h.2 t' hgt)

section Bounds
variable {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) {b : Fin N₁ → B₁} {T : ℕ}

theorem JL_take_update (J : Fin T → Fin N₁) (t : Fin T) (y : Fin N₁) (n : ℕ) (hn : n ≤ t) :
    (JL (B₁ := B₁) (Function.update J t y)).take n = (JL (B₁ := B₁) J).take n := by
  apply List.ext_getElem
  · simp [length_JL]
  · intro i h1 h2
    simp only [List.getElem_take, JL_getElem]
    simp only [List.length_take, length_JL] at h1
    rw [Function.update_of_ne]
    intro h; have := congrArg Fin.val h; simp at this; omega

theorem rds_update (ω : R) (J : Fin T → Fin N₁) (t k : Fin T) (hk : k < t) (y : Fin N₁) :
    rds O b ω (Function.update J t y) k = rds O b ω J k := by
  unfold rds cfg
  rw [JL_take_update J t y k (le_of_lt hk), Function.update_of_ne (ne_of_lt hk)]

theorem rds_length (p : ℕ) (hp : O.WorstCaseOverhead p) (ω : R) (J : Fin T → Fin N₁)
    (k : Fin T) : (rds O b ω J k).length ≤ p := by
  unfold rds; rw [← reads_one O (fun _ => none)]; exact hp.1 _ _ _ _

theorem card_U_le (p : ℕ) (hp : O.WorstCaseOverhead p) (ω : R) (J : Fin T → Fin N₁) :
    (Finset.univ.biUnion (fun k : Fin T => (rds O b ω J k).toFinset)).card ≤ T * p := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ k : Fin T, (rds O b ω J k).toFinset.card ≤ ∑ _k : Fin T, p := by
        apply Finset.sum_le_sum; intro k _
        exact (List.toFinset_card_le _).trans (rds_length O p hp ω J k)
    _ = T * p := by simp

theorem card_fun_fin : Fintype.card (Fin T → Fin N₁) = N₁ ^ T := by simp

/-- Bad event 2: the test ball sits in a register after the first stage. -/
theorem card_E2 (hb : Function.Injective b) (ω : R) (t : Fin T) :
    N₁ * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      ∃ j, (cfgW O b ω).st.2 j = some (b (J t)))).card ≤ N₁ ^ T * r := by
  rw [Finset.card_filter]
  have h := sum_coord t (fun (_ : Fin T → Fin N₁) x =>
    if ∃ j, (cfgW O b ω).st.2 j = some (b x) then 1 else 0) (fun _ _ _ => rfl)
  simp only [Fintype.card_fin] at h
  rw [h]
  have hx : (Finset.univ.filter (fun x : Fin N₁ => ∃ j, (cfgW O b ω).st.2 j = some (b x))).card
      ≤ r := by
    have := card_witness_le (Finset.univ : Finset (Fin r))
      (fun j x => (cfgW O b ω).st.2 j = some (b x)) (by
        intro j x x' h1 h2; rw [h1] at h2; exact hb (Option.some.inj h2))
    simpa using this
  calc ∑ _J : Fin T → Fin N₁, ∑ x : Fin N₁,
        (if ∃ j, (cfgW O b ω).st.2 j = some (b x) then 1 else 0)
      ≤ ∑ _J : Fin T → Fin N₁, r := by
        apply Finset.sum_le_sum; intro J _
        rw [← Finset.card_filter]; exact hx
    _ = N₁ ^ T * r := by simp

/-- Bad event 3: the test ball's cell was read before step `t`. -/
theorem card_E3 (p : ℕ) (hp : O.WorstCaseOverhead p) (hb : Function.Injective b) (ω : R)
    (t : Fin T) :
    N₁ * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      ∃ x, (cfgW O b ω).mem x = some (Sum.inl (b (J t))) ∧
        ∃ k : Fin T, k < t ∧ x ∈ rds O b ω J k)).card ≤ N₁ ^ T * (T * p) := by
  rw [Finset.card_filter]
  have h := sum_coord t (fun J x =>
    if ∃ y, (cfgW O b ω).mem y = some (Sum.inl (b x)) ∧
        ∃ k : Fin T, k < t ∧ y ∈ rds O b ω J k then 1 else 0) (by
      intro J z x
      congr 1
      apply propext
      constructor
      · rintro ⟨y, hy, k, hk, hyk⟩; exact ⟨y, hy, k, hk, by rwa [rds_update O ω J t k hk] at hyk⟩
      · rintro ⟨y, hy, k, hk, hyk⟩; exact ⟨y, hy, k, hk, by rwa [rds_update O ω J t k hk]⟩)
  simp only [Fintype.card_fin] at h
  rw [h]
  have hx : ∀ J : Fin T → Fin N₁, (Finset.univ.filter (fun x : Fin N₁ =>
      ∃ y, (cfgW O b ω).mem y = some (Sum.inl (b x)) ∧
        ∃ k : Fin T, k < t ∧ y ∈ rds O b ω J k)).card ≤ T * p := by
    intro J
    refine le_trans ?_ (card_U_le O (b := b) p hp ω J)
    have hw := card_witness_le (Finset.univ.biUnion (fun k : Fin T => (rds O b ω J k).toFinset))
      (fun y x => (cfgW O b ω).mem y = some (Sum.inl (b x))) (by
        intro y x x' h1 h2; rw [h1] at h2
        exact hb (Sum.inl.inj (Option.some.inj h2)))
    refine le_trans (Finset.card_le_card ?_) hw
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨y, hy, k, -, hyk⟩ := hx
    exact ⟨y, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, List.mem_toFinset.2 hyk⟩, hy⟩
  calc ∑ J : Fin T → Fin N₁, ∑ x : Fin N₁,
        (if ∃ y, (cfgW O b ω).mem y = some (Sum.inl (b x)) ∧
          ∃ k : Fin T, k < t ∧ y ∈ rds O b ω J k then 1 else 0)
      ≤ ∑ _J : Fin T → Fin N₁, T * p := by
        apply Finset.sum_le_sum; intro J _
        rw [← Finset.card_filter]; exact hx J
    _ = N₁ ^ T * (T * p) := by simp

/-- Size of `Sset` at the end of the second stage, via the bad events of `Sset_bad`. -/
theorem card_Sset_le (p : ℕ) (hp : O.WorstCaseOverhead p) (hbb : O.IsBallsInBins)
    (hb : Function.Injective b) (ω : R) (J : Fin T → Fin N₁) :
    (Sset O b ω (stT O b ω J)).card ≤ T * p + (Finset.univ.filter (fun j : Fin N₁ =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card := by
  have hsub : Sset O b ω (stT O b ω J) ⊆
      Finset.univ.filter (fun j : Fin N₁ => ∃ y ∈ Finset.univ.biUnion
          (fun k : Fin T => (rds O b ω J k).toFinset),
          (cfgW O b ω).mem y = some (Sum.inl (b j))) ∪
      Finset.univ.filter (fun j : Fin N₁ =>
        O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j])) := by
    intro j hj
    rcases Sset_bad O hbb hb ω J j hj with ⟨x, hx, k, hk⟩ | h
    · apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, List.mem_toFinset.2 hk⟩, hx⟩
    · apply Finset.mem_union_right; simpa using h
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add_right
  refine le_trans ?_ (card_U_le O (b := b) p hp ω J)
  exact card_witness_le _ (fun y j => (cfgW O b ω).mem y = some (Sum.inl (b j))) (by
    intro y x x' h1 h2; rw [h1] at h2
    exact hb (Sum.inl.inj (Option.some.inj h2)))

/-- The number of hits of the end-of-stage `Sset`. -/
noncomputable def hits (ω : R) (J : Fin T → Fin N₁) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω (stT O b ω J))).card

/-- Pointwise split of `hits`. -/
theorem sum_hits_le (ω : R) (u : ℕ) :
    ∑ J : Fin T → Fin N₁, hits O (b := b) ω J ≤
      N₁ ^ T * u +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card := by
  have hpt : ∀ J : Fin T → Fin N₁, hits O (b := b) ω J ≤ u +
      T * (if N₁ < 20 * (Sset O b ω (stT O b ω J)).card then 1 else 0) +
      T * (if 20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J
        then 1 else 0) := by
    intro J
    have hT : hits O (b := b) ω J ≤ T := by
      unfold hits
      exact (Finset.card_le_univ _).trans (by simp)
    by_cases h1 : N₁ < 20 * (Sset O b ω (stT O b ω J)).card
    · simp only [h1, if_true]; omega
    · by_cases h2 : u ≤ hits O (b := b) ω J
      · have : 20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ := by omega
        simp only [h1, if_false, this, h2, and_self, if_true]; omega
      · simp only [h1, if_false, h2, and_false]; omega
  refine (Finset.sum_le_sum (fun J _ => hpt J)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  simp

/-- Union bound over states plus the exponential-moment tail bound. -/
theorem card_tail (ω : R) (u : ℕ) :
    2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card ≤
      Fintype.card (BState m r B₁) * (N₁ + N₁ / 20) ^ T := by
  set good := Finset.univ.filter (fun st : BState m r B₁ => 20 * (Sset O b ω st).card ≤ N₁)
  have hsub : Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J) ⊆
      good.biUnion (fun st => Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)) := by
    intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    refine Finset.mem_biUnion.2 ⟨stT O b ω J, by simp [good, hJ.1], ?_⟩
    simpa [hits] using hJ.2
  have h1 := Finset.card_le_card hsub
  have h2 := (Finset.card_biUnion_le (s := good) (t := fun st => Finset.univ.filter
    (fun J : Fin T → Fin N₁ => u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)))
  have h3 : ∀ st ∈ good, 2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)).card ≤
      (N₁ + N₁ / 20) ^ T := by
    intro st hst
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hst
    have hm := card_le_pow_markov (fun J : Fin T → Fin N₁ =>
      (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card) u
    have hs := sum_two_pow_hits (ι := Fin T) (Sset O b ω st)
    simp only [Fintype.card_fin] at hs
    rw [mul_comm]
    refine hm.trans (hs.le.trans ?_)
    apply Nat.pow_le_pow_left
    have : (Sset O b ω st).card ≤ N₁ / 20 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    omega
  calc 2 ^ u * _ ≤ 2 ^ u * ∑ st ∈ good, (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)).card :=
        Nat.mul_le_mul_left _ (h1.trans h2)
    _ = ∑ st ∈ good, 2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _st ∈ good, (N₁ + N₁ / 20) ^ T := Finset.sum_le_sum h3
    _ = good.card * (N₁ + N₁ / 20) ^ T := by simp
    _ ≤ Fintype.card (BState m r B₁) * (N₁ + N₁ / 20) ^ T :=
        Nat.mul_le_mul_right _ (Finset.card_le_univ _)

end Bounds

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

theorem sum_card_comm {α β : Type} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a x, Decidable (P a x)] :
    ∑ a : α, (Finset.univ.filter (fun x : β => P a x)).card =
      ∑ x : β, (Finset.univ.filter (fun a : α => P a x)).card := by
  simp only [Finset.card_filter]; exact Finset.sum_comm

theorem sum3_swap {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (P : α → β → γ → Prop)
    [∀ a x c, Decidable (P a x c)] :
    ∑ a : α, ∑ x : β, (Finset.univ.filter (fun c : γ => P a x c)).card =
      ∑ c : γ, ∑ x : β, (Finset.univ.filter (fun a : α => P a x c)).card := by
  simp only [Finset.card_filter]
  calc _ = ∑ a : α, ∑ c : γ, ∑ x : β, (if P a x c then 1 else 0) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c : γ, ∑ a : α, ∑ x : β, (if P a x c then 1 else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- The tail term is small. -/
theorem tail_real (s : ℝ) (cS : ℕ) (hc : 0 < cS) (hs : Real.log cS = s * Real.log 2)
    (T u : ℕ) (hu : T ≤ 4 * u + 3) (hsT : s ≤ ((T : ℝ) + 1) / 10 ^ 4) (hT : 10 ^ 6 ≤ T) :
    (cS : ℝ) * (21 / 20) ^ T ≤ 1 / 8 * 2 ^ u := by
  have hcpos : (0 : ℝ) < cS := by exact_mod_cast hc
  have hL : 0 < (cS : ℝ) * (21 / 20) ^ T := by positivity
  rw [← Real.log_le_log_iff hL (by positivity)]
  rw [Real.log_mul hcpos.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, hs]
  have h8 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
    rw [show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [h8]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have h2120 : Real.log (21 / 20 : ℝ) ≤ 1 / 20 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 21 / 20 by norm_num); linarith
  have hTr : (10 : ℝ) ^ 6 ≤ T := by exact_mod_cast hT
  have hur : (T : ℝ) ≤ 4 * u + 3 := by exact_mod_cast hu
  have hlog2pos : 0 < Real.log 2 := by linarith
  have e1 : s * Real.log 2 ≤ ((T : ℝ) + 1) / 10 ^ 4 * Real.log 2 :=
    mul_le_mul_of_nonneg_right hsT hlog2pos.le
  have e2 : (T : ℝ) * Real.log (21 / 20) ≤ T * (1 / 20) :=
    mul_le_mul_of_nonneg_left h2120 (Nat.cast_nonneg _)
  have e3 : ((T : ℝ) - 3) / 4 * Real.log 2 ≤ (u : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog2pos.le
  have e4 : (T : ℝ) * 0.6931471803 ≤ T * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg _)
  have e5 : (T : ℝ) * Real.log 2 ≤ T * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2'.le (Nat.cast_nonneg _)
  nlinarith

/-- `r ≤ s` and `log |StSp| = s log 2`. -/
theorem stateSize_facts (m r : ℕ) (B₁ : Type) [Fintype B₁] (hB : 1 ≤ Fintype.card B₁) :
    0 < Fintype.card (BState m r B₁) ∧
    Real.log (Fintype.card (BState m r B₁)) = stateSize m r B₁ * Real.log 2 ∧
    (r : ℝ) ≤ stateSize m r B₁ := by
  have hcard : Fintype.card (BState m r B₁) = 2 ^ m * (Fintype.card B₁ + 1) ^ r := by
    simp [BState, Fintype.card_prod, Fintype.card_option]
  have hpos : 0 < Fintype.card (BState m r B₁) := by rw [hcard]; positivity
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hpos, ?_, ?_⟩
  · unfold stateSize Real.logb; field_simp
  · unfold stateSize
    have h2r : (2 : ℝ) ^ r ≤ Fintype.card (BState m r B₁) := by
      rw [hcard]; push_cast
      have h1 : (2 : ℝ) ^ r ≤ ((Fintype.card B₁ : ℝ) + 1) ^ r := by
        apply pow_le_pow_left₀ (by norm_num)
        have : (1 : ℝ) ≤ Fintype.card B₁ := by exact_mod_cast hB
        linarith
      have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) r]
    calc (r : ℝ) = Real.logb 2 (2 ^ r) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 (Fintype.card (BState m r B₁)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2r

section MainProof
variable {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) {b : Fin N₁ → B₁} {T : ℕ}

theorem card_notG (p : ℕ) (hp : O.WorstCaseOverhead p) (hbb : O.IsBallsInBins)
    (hb : Function.Injective b) (hN : 0 < N₁) (hTp : 100 * (T * p) ≤ N₁) (J : Fin T → Fin N₁)
    (hcorJ : ∀ j : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card : ℝ) ≤
        0.001 * Fintype.card R) :
    ((Finset.univ.filter (fun ω : R => N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) ≤
      0.025 * Fintype.card R := by
  set F : R → ℕ := fun ω => (Finset.univ.filter (fun j : Fin N₁ =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card with hF
  have hsub : Finset.univ.filter (fun ω : R => N₁ < 20 * (Sset O b ω (stT O b ω J)).card) ⊆
      Finset.univ.filter (fun ω : R => N₁ < 25 * F ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have := card_Sset_le O p hp hbb hb ω J
    simp only [hF]
    omega
  have hmk : (Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card * N₁ ≤ ∑ ω, 25 * F ω := by
    calc _ = ∑ ω ∈ Finset.univ.filter (fun ω : R => N₁ < 25 * F ω), N₁ := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : R => N₁ < 25 * F ω), 25 * F ω := by
          apply Finset.sum_le_sum; intro ω hω
          simp only [Finset.mem_filter] at hω; omega
      _ ≤ ∑ ω, 25 * F ω := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum : ∑ ω, F ω = ∑ j : Fin N₁, (Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card :=
    sum_card_comm (fun ω j => O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))
  rw [← Finset.mul_sum, hsum] at hmk
  have h1 : ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) * N₁ ≤
      25 * ∑ j : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card : ℝ) := by
    exact_mod_cast hmk
  have h2 : ∑ j : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card : ℝ) ≤
      N₁ * (0.001 * Fintype.card R) := by
    calc _ ≤ ∑ _j : Fin N₁, 0.001 * (Fintype.card R : ℝ) := Finset.sum_le_sum (fun j _ => hcorJ j)
      _ = _ := by simp
  have h3 := Finset.card_le_card hsub
  have hNr : (0:ℝ) < N₁ := by exact_mod_cast hN
  have h4 : ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) * N₁ ≤
      (0.025 * Fintype.card R) * N₁ := by nlinarith
  calc _ ≤ ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) := by exact_mod_cast h3
    _ ≤ _ := le_of_mul_le_mul_right h4 hNr

theorem card_G_real (ω : R) (u : ℕ)
    (htail : (Fintype.card (BState m r B₁) : ℝ) * (21 / 20) ^ T ≤ 1 / 8 * 2 ^ u) :
    ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card : ℝ) ≤
      1 / 8 * (N₁ : ℝ) ^ T := by
  have h := card_tail O (b := b) (T := T) ω u
  set X := (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card with hX
  set c := Fintype.card (BState m r B₁) with hc
  have hr : (2 : ℝ) ^ u * (X : ℝ) ≤ (c : ℝ) * ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T := by
    exact_mod_cast h
  have h20 : ((N₁ / 20 : ℕ) : ℝ) ≤ (N₁ : ℝ) / 20 := Nat.cast_div_le
  have hpow : ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T ≤ (21 / 20) ^ T * (N₁ : ℝ) ^ T := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (N₁ : ℝ) ^ T := by positivity
  have h3 : (2 : ℝ) ^ u * (X : ℝ) ≤ (2 : ℝ) ^ u * (1 / 8 * (N₁ : ℝ) ^ T) := by
    calc (2 : ℝ) ^ u * (X : ℝ) ≤ (c : ℝ) * ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T := hr
      _ ≤ (c : ℝ) * ((21 / 20) ^ T * (N₁ : ℝ) ^ T) := mul_le_mul_of_nonneg_left hpow hc0
      _ = ((c : ℝ) * (21 / 20) ^ T) * (N₁ : ℝ) ^ T := by ring
      _ ≤ (1 / 8 * 2 ^ u) * (N₁ : ℝ) ^ T := mul_le_mul_of_nonneg_right htail hN0
      _ = (2 : ℝ) ^ u * (1 / 8 * (N₁ : ℝ) ^ T) := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

end MainProof

/-- Queries of the deterministic adversary indexed by `(J, t, j)`. -/
def qsA {N₁ : ℕ} {B₁ : Type} (b : Fin N₁ → B₁) {T : ℕ} (J : Fin T → Fin N₁) (t : Fin T)
    (j : Fin N₁) : List (QPair N₁ B₁) :=
  (List.finRange N₁).map (fun i => QPair.wr i (b i) i (b i)) ++
    List.ofFn (fun k => QPair.rd (J k) (J k)) ++ [QPair.rd (J t) j]

theorem qsA_pick {N₁ : ℕ} {B₁ : Type} (b : Fin N₁ → B₁) {T : ℕ} (J : Fin T → Fin N₁) (t : Fin T)
    (j : Fin N₁) (β : Bool) :
    (qsA b J t j).map (fun q => q.pick β) = Wops b ++ JL J ++ [Op.rd (if β then j else J t)] := by
  cases β <;> simp [qsA, Wops, JL, QPair.pick, List.map_ofFn, Function.comp_def]

end OneRoundORAM


namespace OneRoundORAM
open Classical

section KRound
variable {k : ℕ} {B₁ B₂ St R : Type} {N₁ N₂ : ℕ}

/-- Partition property for a fixed set `P`. -/
def PartP (O : Scheme k B₁ B₂ St R N₁ N₂) (P : Finset (Fin N₂)) : Prop :=
  ∀ (i : Fin k), i.val + 1 < k → ∀ dr op st ω, ∀ a ∈ O.access i dr op st ω, a ∈ P

theorem foldl_reads_congr (O : Scheme k B₁ B₂ St R N₁ N₂) (P : Finset (Fin N₂))
    (hP : PartP O P) (M M' : Fin N₂ → Option B₂) (hM : ∀ y ∈ P, M y = M' y)
    (op : Op N₁ B₁) (st : St) (ω : R) (l : List (Fin k)) :
    ∀ (acc : List (Fin N₂)), l.Pairwise (· < ·) → (∀ a ∈ acc, a ∈ P) →
      l.foldl (fun rds i => rds ++ O.access i (rds.map M) op st ω) acc =
      l.foldl (fun rds i => rds ++ O.access i (rds.map M') op st ω) acc := by
  induction l with
  | nil => intro acc _ _; rfl
  | cons i l ih =>
    intro acc hl hacc
    have hmap : acc.map M = acc.map M' := List.map_congr_left (fun a ha => hM a (hacc a ha))
    simp only [List.foldl_cons, hmap]
    cases l with
    | nil => rfl
    | cons j l' =>
      apply ih _ (List.Pairwise.of_cons hl)
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hacc a h
      · apply hP i _ _ _ _ _ a h
        have hij : i < j := List.rel_of_pairwise_cons hl (by simp)
        have := j.isLt
        have : i.val < j.val := hij
        omega

/-- In a partition-restricted scheme, the cells read depend on memory only through `P`. -/
theorem reads_congr (O : Scheme k B₁ B₂ St R N₁ N₂) (P : Finset (Fin N₂)) (hP : PartP O P)
    (M M' : Fin N₂ → Option B₂) (hM : ∀ y ∈ P, M y = M' y) (op : Op N₁ B₁) (st : St) (ω : R) :
    O.reads M op st ω = O.reads M' op st ω :=
  foldl_reads_congr O P hP M M' hM op st ω _ [] (List.pairwise_lt_finRange k) (by simp)

end KRound

section StayK
variable {k : ℕ} {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}

theorem onlyAt_step_k (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (P : Finset (Fin N₂)) (hP : PartP O P)
    (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (op : Op N₁ B₁) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x) (hxP : x ∉ P)
    (hxr : x ∉ O.reads c.mem op c.st ω) (hop : op.ball ≠ some β) :
    OnlyAt (O.step ω c op).2 β x := by
  by_cases hx : c.mem x = some (Sum.inl β)
  · set c₀ : Config (BState m r B₁) (BBlock B₁ w₂) N₂ := ⟨c.st, Function.update c.mem x none⟩
    have h0 : ballCount c₀ β = 0 := by
      apply ballCount_zero_of_onlyAt c₀ β x
      · refine ⟨fun y hy => ?_, h.2⟩
        simp only [c₀, Function.update_of_ne hy]; exact h.1 y hy
      · simp [c₀]
    have hreads : O.reads c₀.mem op c₀.st ω = O.reads c.mem op c.st ω := by
      apply reads_congr O P hP
      intro y hy
      have hyx : y ≠ x := fun e => hxP (e ▸ hy)
      simp [c₀, Function.update_of_ne hyx]
    have hdr : (O.reads c.mem op c.st ω).map c₀.mem = (O.reads c.mem op c.st ω).map c.mem := by
      apply List.map_congr_left
      intro y hy
      have hyx : y ≠ x := fun e => hxr (e ▸ hy)
      simp [c₀, Function.update_of_ne hyx]
    have hstep := (hbb.2 ω c₀ op).1 β
    rw [h0] at hstep
    simp only [hop, if_false, add_zero, Nat.le_zero] at hstep
    have hz := onlyAt_of_ballCount_zero _ β x hstep
    have e1 : (O.step ω c₀ op).2.st = (O.step ω c op).2.st := by
      simp only [Scheme.step]; rw [hreads, hdr]
    have e2 : ∀ y, y ≠ x → (O.step ω c₀ op).2.mem y = (O.step ω c op).2.mem y := by
      intro y hy
      simp only [Scheme.step]; rw [hreads, hdr]
      apply applyWrites_congr
      simp [c₀, Function.update_of_ne hy]
    refine ⟨fun y hy => ?_, fun j => ?_⟩
    · rw [← e2 y hy]; exact hz.1 y hy
    · rw [← e1]; exact hz.2 j
  · have h0 := ballCount_zero_of_onlyAt c β x h hx
    have hstep := (hbb.2 ω c op).1 β
    rw [h0] at hstep
    simp only [hop, if_false, add_zero, Nat.le_zero] at hstep
    exact onlyAt_of_ballCount_zero _ β x hstep

theorem onlyAt_run_k (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (P : Finset (Fin N₂)) (hP : PartP O P)
    (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (L : List (Op N₁ B₁)) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x) (hxP : x ∉ P)
    (hball : ∀ op ∈ L, op.ball ≠ some β) :
    ∀ n (hn : n ≤ L.length),
      (∀ i (hi : i < n), x ∉ O.reads (O.configAfter ω c (L.take i)).mem (L[i]'(by omega))
          (O.configAfter ω c (L.take i)).st ω) →
      OnlyAt (O.configAfter ω c (L.take n)) β x := by
  intro n
  induction n with
  | zero => intro _ _; simpa [Scheme.configAfter] using h
  | succ n ih =>
    intro hn hx
    rw [configAfter_take_succ O ω c L n (by omega)]
    apply onlyAt_step_k O hbb P hP ω _ _ β x
    · exact ih (by omega) (fun i hi => hx i (by omega))
    · exact hxP
    · exact hx n (by omega)
    · exact hball _ (List.getElem_mem _)

theorem read_of_onlyAt_k (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (a : Fin N₁) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x)
    (hout : (O.step ω c (.rd a)).1.1 = some β) :
    c.mem x = some (Sum.inl β) ∧ x ∈ O.reads c.mem (.rd a) c.st ω := by
  have hpos := present O hbb ω c a β hout
  have hx : c.mem x = some (Sum.inl β) := by
    by_contra hx
    have := ballCount_zero_of_onlyAt c β x h hx; omega
  refine ⟨hx, hit O hbb ω c a β x hx ?_ hout⟩
  unfold ballCount
  have h1 : (Finset.univ.filter (fun i => c.mem i = some (Sum.inl β))) ⊆ {x} := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    by_contra hyx
    exact h.1 y (by simpa using hyx) hy
  have h2 : (Finset.univ.filter (fun j => c.st.2 j = some β)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro j _; exact h.2 j
  have := Finset.card_le_card h1
  rw [h2]; simp only [Finset.card_singleton, Finset.card_empty] at this ⊢; omega

end StayK

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

section Window
variable {k : ℕ} {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁) {T : ℕ}

/-- Configuration at the start of a window (after the writes and the read list `L₀`). -/
def c0 (ω : R) (L₀ : List (Op N₁ B₁)) : Config (BState m r B₁) (BBlock B₁ w₂) N₂ :=
  O.configAfter ω O.initConfig (Wops b ++ L₀)

/-- Configuration after the first `n` operations of `Y` inside the window. -/
def cfgY (ω : R) (L₀ Y : List (Op N₁ B₁)) (n : ℕ) : Config (BState m r B₁) (BBlock B₁ w₂) N₂ :=
  O.configAfter ω (c0 O b ω L₀) (Y.take n)

/-- Physical reads of operation `op` issued after `n` operations of `Y`. -/
def rdsAt (ω : R) (L₀ Y : List (Op N₁ B₁)) (n : ℕ) (op : Op N₁ B₁) : List (Fin N₂) :=
  O.reads (cfgY O b ω L₀ Y n).mem op (cfgY O b ω L₀ Y n).st ω

/-- Total number of cells read along `Y`. -/
def budget (ω : R) (L₀ Y : List (Op N₁ B₁)) : ℕ :=
  ∑ i : Fin Y.length, (rdsAt O b ω L₀ Y i Y[i]).length

/-- Memory restricted to `P` (everything else `⊥`). -/
def restrictP (P : Finset (Fin N₂)) (M : Fin N₂ → Option (BBlock B₁ w₂)) :
    Fin N₂ → Option (BBlock B₁ w₂) :=
  fun y => if y ∈ P then M y else none

/-- Addresses whose ball sits outside `P` at the window start, in a cell that a read of that
address from effective state `(st, M)` would not touch. -/
noncomputable def SsetK (P : Finset (Fin N₂)) (ω : R) (L₀ : List (Op N₁ B₁))
    (st : BState m r B₁) (M : Fin N₂ → Option (BBlock B₁ w₂)) : Finset (Fin N₁) :=
  Finset.univ.filter (fun a => ∃ x, x ∉ P ∧ (c0 O b ω L₀).mem x = some (Sum.inl (b a)) ∧
    x ∉ O.reads M (.rd a) st ω)

theorem ideal_Wk (L : List (Op N₁ B₁)) (hL : ∀ op ∈ L, ∃ a, op = Op.rd a) (a : Fin N₁) :
    idealAfter (fun _ => none) (Wops b ++ L) a = some (b a) := by
  rw [idealAfter_append, idealAfter_rds _ L hL, Wops, idealAfter_writes]
  simp

theorem out_of_not_fails_k (ω : R) (L₁ L₂ : List (Op N₁ B₁))
    (hL : ∀ op ∈ L₁, ∃ a, op = Op.rd a) (a : Fin N₁)
    (h : ¬ O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ L₁ ++ Op.rd a :: L₂)) :
    (O.step ω (O.configAfter ω O.initConfig (Wops b ++ L₁)) (.rd a)).1.1 = some (b a) := by
  have h2 := not_fails_append O ω _ _ _ _ h
  rw [not_fails_rd O ω _ _ a _ h2]
  exact ideal_Wk b L₁ hL a

theorem ballCount_after_le (hbb : O.IsBallsInBins) (ω : R) (L : List (Op N₁ B₁))
    (hL : ∀ op ∈ L, ∃ a, op = Op.rd a) (c) (β : B₁) :
    ballCount (O.configAfter ω c L) β ≤ ballCount c β := by
  have h := ballCount_configAfter_le O hbb ω β c L
  have h0 : L.countP (fun op => op.ball = some β) = 0 := by
    rw [List.countP_eq_zero]
    intro op hop
    obtain ⟨a, rfl⟩ := hL op hop
    simp [Op.ball]
  rw [h0] at h; exact h

theorem ballCount_W_le (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (L₀ : List (Op N₁ B₁)) (hL₀ : ∀ op ∈ L₀, ∃ a, op = Op.rd a) (i : Fin N₁) :
    ballCount (c0 O b ω L₀) (b i) ≤ 1 := by
  unfold c0
  rw [configAfter_append]
  refine (ballCount_after_le O hbb ω L₀ hL₀ _ _).trans ?_
  have h := ballCount_configAfter_le O hbb ω (b i) O.initConfig (Wops b)
  rw [ballCount_init O hbb] at h
  refine h.trans ?_
  simp only [zero_add]
  apply countP_le_one
  · unfold Wops
    apply List.Nodup.map _ (List.nodup_finRange N₁)
    intro x y hxy; simp only [Op.wr.injEq] at hxy; exact hxy.1
  · intro x hx y hy hpx hpy
    simp only [Wops, List.mem_map] at hx hy
    obtain ⟨i₁, -, rfl⟩ := hx
    obtain ⟨i₂, -, rfl⟩ := hy
    simp only [Op.ball, decide_eq_true_eq, Option.some.injEq] at hpx hpy
    rw [hb (hpx.trans hpy.symm)]

/-- Balls never written have no copies. -/
theorem ballCount_foreign (hbb : O.IsBallsInBins) (ω : R) (L : List (Op N₁ B₁))
    (hL : ∀ op ∈ L, ∃ a, op = Op.rd a) (β : B₁) (hβ : ∀ i, b i ≠ β) :
    ballCount (O.configAfter ω O.initConfig (Wops b ++ L)) β = 0 := by
  rw [configAfter_append]
  have h1 := ballCount_after_le O hbb ω L hL (O.configAfter ω O.initConfig (Wops b)) β
  have h := ballCount_configAfter_le O hbb ω β O.initConfig (Wops b)
  rw [ballCount_init O hbb] at h
  have h0 : (Wops (B₁ := B₁) b).countP (fun op => op.ball = some β) = 0 := by
    rw [List.countP_eq_zero]
    intro op hop
    simp only [Wops, List.mem_map] at hop
    obtain ⟨i, -, rfl⟩ := hop
    simp [Op.ball, hβ i]
  omega

theorem rd_only_append (L₁ L₂ : List (Op N₁ B₁)) (h₁ : ∀ op ∈ L₁, ∃ a, op = Op.rd a)
    (h₂ : ∀ op ∈ L₂, ∃ a, op = Op.rd a) : ∀ op ∈ L₁ ++ L₂, ∃ a, op = Op.rd a := by
  intro op hop
  rcases List.mem_append.1 hop with h | h
  · exact h₁ op h
  · exact h₂ op h

theorem cfgY_eq (ω : R) (L₀ Y : List (Op N₁ B₁)) (n : ℕ) :
    cfgY O b ω L₀ Y n = O.configAfter ω O.initConfig (Wops b ++ (L₀ ++ Y.take n)) := by
  unfold cfgY c0; simp only [← List.append_assoc, configAfter_append]

theorem cfgY_window (ω : R) (L₀ X : List (Op N₁ B₁)) (J : Fin T → Fin N₁) (n : ℕ) (hn : n ≤ T) :
    cfgY O b ω L₀ (JL J ++ X) n = cfgY O b ω L₀ (JL J) n := by
  unfold cfgY
  rw [List.take_append_of_le_length (by simp [length_JL]; omega)]

/-- Left world: if the test does not fire, one of the bad events happened. -/
theorem left_bad_k (hbb : O.IsBallsInBins) (hb : Function.Injective b)
    (P : Finset (Fin N₂)) (hP : PartP O P) (ω : R) (L₀ X rest : List (Op N₁ B₁))
    (hL₀ : ∀ op ∈ L₀, ∃ a, op = Op.rd a) (hX : ∀ op ∈ X, ∃ a, op = Op.rd a)
    (J : Fin T → Fin N₁) (t : Fin T)
    (h1 : ¬ O.failsFrom ω O.initConfig (fun _ => none)
      (Wops b ++ (L₀ ++ (JL J ++ X)) ++ Op.rd (J t) :: rest))
    (h2 : ¬ ((∃ j, (c0 O b ω L₀).st.2 j = some (b (J t))) ∨
      (∃ x ∈ P, (c0 O b ω L₀).mem x = some (Sum.inl (b (J t))))))
    (h3 : ¬ ∃ x, (c0 O b ω L₀).mem x = some (Sum.inl (b (J t))) ∧
      ∃ k : Fin T, k < t ∧ x ∈ rdsAt O b ω L₀ (JL J) k (.rd (J k)))
    (h4 : J t ∉ SsetK O b P ω L₀ (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).st
      (restrictP P (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).mem)) :
    ∃ x ∈ O.reads (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).mem (.rd (J t))
        (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).st ω,
      x ∈ rdsAt O b ω L₀ (JL J) t (.rd (J t)) ∧
      ∀ k : Fin T, k < t → x ∉ rdsAt O b ω L₀ (JL J) k (.rd (J k)) := by
  push Not at h2
  have ht : (t : ℕ) < (JL (B₁ := B₁) J).length := by simp [length_JL]
  have hsplit : Wops b ++ (L₀ ++ (JL J ++ X)) ++ Op.rd (J t) :: rest =
      Wops b ++ (L₀ ++ (JL J).take t) ++ Op.rd (J t) ::
        ((JL J).drop (t + 1) ++ X ++ Op.rd (J t) :: rest) := by
    rw [list_split_app (JL (B₁ := B₁) J) t ht X, JL_getElem]
    simp
  rw [hsplit] at h1
  have hout := out_of_not_fails_k O b ω _ _
    (rd_only_append _ _ hL₀ (fun op hop => JL_rd J op (List.mem_of_mem_take hop))) _ h1
  rw [← cfgY_eq] at hout
  have hpos := present O hbb ω _ _ _ hout
  have hle : ballCount (cfgY O b ω L₀ (JL J) t) (b (J t)) ≤ ballCount (c0 O b ω L₀) (b (J t)) :=
    ballCount_after_le O hbb ω _ (fun op hop => JL_rd J op (List.mem_of_mem_take hop)) _ _
  have hposW := lt_of_lt_of_le hpos hle
  rw [ballCount_pos_iff] at hposW
  rcases hposW with ⟨x, hx⟩ | ⟨j, hj⟩
  swap; · exact absurd hj (h2.1 j)
  have hxP : x ∉ P := fun hxP => h2.2 x hxP hx
  have hnot : ∀ k : Fin T, k < t → x ∉ rdsAt O b ω L₀ (JL J) k (.rd (J k)) :=
    fun k hk hxk => h3 ⟨x, hx, k, hk, hxk⟩
  have h0 := onlyAt_of_le_one _ _ _ hx (ballCount_W_le O b hbb hb ω L₀ hL₀ (J t))
  have honly := onlyAt_run_k O hbb P hP ω (c0 O b ω L₀) (JL (B₁ := B₁) J) (b (J t)) x h0 hxP
    (fun op hop => by obtain ⟨a, rfl⟩ := JL_rd J op hop; simp [Op.ball])
    t (by simp [length_JL])
    (fun i hi => by
      have hiT : i < T := by omega
      have := hnot ⟨i, hiT⟩ hi
      rw [JL_getElem]
      exact this)
  obtain ⟨-, hxt⟩ := read_of_onlyAt_k O hbb ω _ _ _ x honly hout
  refine ⟨x, ?_, hxt, hnot⟩
  have hxT : x ∈ O.reads (restrictP P (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).mem) (.rd (J t))
      (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).st ω := by
    by_contra hc
    exact h4 (by simp only [SsetK, Finset.mem_filter, Finset.mem_univ, true_and]
                 exact ⟨x, hxP, hx, hc⟩)
  rwa [reads_congr O P hP (restrictP P (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).mem)
    (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).mem (fun y hy => by simp [restrictP, hy])] at hxT

/-- Addresses in `SsetK` at the test were read in the window or make the scheme err. -/
theorem Sset_bad_k (hbb : O.IsBallsInBins) (hb : Function.Injective b)
    (P : Finset (Fin N₂)) (hP : PartP O P) (ω : R) (L₀ Y : List (Op N₁ B₁))
    (hL₀ : ∀ op ∈ L₀, ∃ a, op = Op.rd a) (hY : ∀ op ∈ Y, ∃ a, op = Op.rd a) (a : Fin N₁)
    (ha : a ∈ SsetK O b P ω L₀ (O.configAfter ω (c0 O b ω L₀) Y).st
      (restrictP P (O.configAfter ω (c0 O b ω L₀) Y).mem)) :
    (∃ x, (c0 O b ω L₀).mem x = some (Sum.inl (b a)) ∧
      ∃ i : Fin Y.length, x ∈ rdsAt O b ω L₀ Y i Y[i]) ∨
    O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ (L₀ ++ Y) ++ [Op.rd a]) := by
  simp only [SsetK, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  obtain ⟨x, hxP, hx, hxn⟩ := ha
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h0 := onlyAt_of_le_one _ _ _ hx (ballCount_W_le O b hbb hb ω L₀ hL₀ a)
  have honly := onlyAt_run_k O hbb P hP ω (c0 O b ω L₀) Y (b a) x h0 hxP
    (fun op hop => by obtain ⟨a', rfl⟩ := hY op hop; simp [Op.ball])
    Y.length le_rfl (fun i hi => h1 x hx ⟨i, hi⟩)
  rw [List.take_length] at honly
  have hout := out_of_not_fails_k O b ω (L₀ ++ Y) [] (rd_only_append _ _ hL₀ hY) a h2
  have hc : O.configAfter ω O.initConfig (Wops b ++ (L₀ ++ Y)) =
      O.configAfter ω (c0 O b ω L₀) Y := by
    unfold c0; simp only [← List.append_assoc, configAfter_append]
  rw [hc] at hout
  obtain ⟨-, hxr⟩ := read_of_onlyAt_k O hbb ω _ _ _ x honly hout
  rw [reads_congr O P hP (restrictP P (O.configAfter ω (c0 O b ω L₀) Y).mem)
    (O.configAfter ω (c0 O b ω L₀) Y).mem (fun y hy => by simp [restrictP, hy])] at hxn
  exact hxn hxr

end Window

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

section WindowBounds
variable {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) {b : Fin N₁ → B₁} {T : ℕ}

theorem rdsAt_update (ω : R) (L₀ : List (Op N₁ B₁)) (J : Fin T → Fin N₁) (t j : Fin T)
    (hj : j < t) (y : Fin N₁) :
    rdsAt O b ω L₀ (JL (Function.update J t y)) j (.rd (Function.update J t y j)) =
      rdsAt O b ω L₀ (JL J) j (.rd (J j)) := by
  unfold rdsAt cfgY
  rw [JL_take_update J t y j (le_of_lt hj), Function.update_of_ne (ne_of_lt hj)]

/-- Bad event 2 (k-round): the test ball is in a register or a partition cell. -/
theorem card_E2_k (hb : Function.Injective b) (P : Finset (Fin N₂)) (ω : R)
    (L₀ : List (Op N₁ B₁)) (t : Fin T) :
    N₁ * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      (∃ j, (c0 O b ω L₀).st.2 j = some (b (J t))) ∨
      (∃ x ∈ P, (c0 O b ω L₀).mem x = some (Sum.inl (b (J t)))))).card ≤
      N₁ ^ T * (r + P.card) := by
  rw [Finset.card_filter]
  have h := sum_coord t (fun (_ : Fin T → Fin N₁) x =>
    if (∃ j, (c0 O b ω L₀).st.2 j = some (b x)) ∨
      (∃ y ∈ P, (c0 O b ω L₀).mem y = some (Sum.inl (b x))) then 1 else 0) (fun _ _ _ => rfl)
  simp only [Fintype.card_fin] at h
  rw [h]
  have hx : (Finset.univ.filter (fun x : Fin N₁ => (∃ j, (c0 O b ω L₀).st.2 j = some (b x)) ∨
      (∃ y ∈ P, (c0 O b ω L₀).mem y = some (Sum.inl (b x))))).card ≤ r + P.card := by
    rw [Finset.filter_or]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · have := card_witness_le (Finset.univ : Finset (Fin r))
        (fun j x => (c0 O b ω L₀).st.2 j = some (b x)) (by
          intro j x x' h1 h2; rw [h1] at h2; exact hb (Option.some.inj h2))
      refine le_trans (Finset.card_le_card (fun x hx => by simpa using hx)) (this.trans (by simp))
    · have := card_witness_le P
        (fun y x => (c0 O b ω L₀).mem y = some (Sum.inl (b x))) (by
          intro y x x' h1 h2; rw [h1] at h2; exact hb (Sum.inl.inj (Option.some.inj h2)))
      exact le_trans (Finset.card_le_card (fun x hx => by simpa using hx)) this
  calc ∑ _J : Fin T → Fin N₁, ∑ x : Fin N₁,
        (if (∃ j, (c0 O b ω L₀).st.2 j = some (b x)) ∨
          (∃ y ∈ P, (c0 O b ω L₀).mem y = some (Sum.inl (b x))) then 1 else 0)
      ≤ ∑ _J : Fin T → Fin N₁, (r + P.card) := by
        apply Finset.sum_le_sum; intro J _
        rw [← Finset.card_filter]; exact hx
    _ = N₁ ^ T * (r + P.card) := by simp

/-- Prefix budget of the window before step `t`. -/
def preBud (ω : R) (L₀ : List (Op N₁ B₁)) (J : Fin T → Fin N₁) (t : Fin T) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin T => j < t), (rdsAt O b ω L₀ (JL J) j (.rd (J j))).length

/-- Bad event 3 (k-round), restricted to a small prefix budget. -/
theorem card_E3_k (hb : Function.Injective b) (ω : R) (L₀ : List (Op N₁ B₁)) (t : Fin T)
    (Bd : ℕ) :
    N₁ * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      (∃ x, (c0 O b ω L₀).mem x = some (Sum.inl (b (J t))) ∧
        ∃ j : Fin T, j < t ∧ x ∈ rdsAt O b ω L₀ (JL J) j (.rd (J j))) ∧
      preBud O (b := b) ω L₀ J t ≤ Bd)).card ≤ N₁ ^ T * Bd := by
  rw [Finset.card_filter]
  have hinv : ∀ J y, preBud O (b := b) ω L₀ (Function.update J t y) t = preBud O (b := b) ω L₀ J t := by
    intro J y
    unfold preBud
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_filter] at hj
    rw [rdsAt_update O ω L₀ J t j hj.2 y]
  have h := sum_coord t (fun J x =>
    if (∃ y, (c0 O b ω L₀).mem y = some (Sum.inl (b x)) ∧
        ∃ j : Fin T, j < t ∧ y ∈ rdsAt O b ω L₀ (JL J) j (.rd (J j))) ∧
      preBud O (b := b) ω L₀ J t ≤ Bd then 1 else 0) (by
      intro J z x
      rw [hinv J z]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨y, hy, j, hj, hyj⟩, hB⟩
        exact ⟨⟨y, hy, j, hj, by rwa [rdsAt_update O ω L₀ J t j hj] at hyj⟩, hB⟩
      · rintro ⟨⟨y, hy, j, hj, hyj⟩, hB⟩
        exact ⟨⟨y, hy, j, hj, by rwa [rdsAt_update O ω L₀ J t j hj]⟩, hB⟩)
  simp only [Fintype.card_fin] at h
  rw [h]
  have hx : ∀ J : Fin T → Fin N₁, (Finset.univ.filter (fun x : Fin N₁ =>
      (∃ y, (c0 O b ω L₀).mem y = some (Sum.inl (b x)) ∧
        ∃ j : Fin T, j < t ∧ y ∈ rdsAt O b ω L₀ (JL J) j (.rd (J j))) ∧
      preBud O (b := b) ω L₀ J t ≤ Bd)).card ≤ Bd := by
    intro J
    by_cases hB : preBud O (b := b) ω L₀ J t ≤ Bd
    · set U := (Finset.univ.filter (fun j : Fin T => j < t)).biUnion
        (fun j => (rdsAt O b ω L₀ (JL J) j (.rd (J j))).toFinset)
      have hU : U.card ≤ Bd := by
        refine (Finset.card_biUnion_le).trans (le_trans ?_ hB)
        unfold preBud
        exact Finset.sum_le_sum (fun j _ => List.toFinset_card_le _)
      have hw := card_witness_le U (fun y x => (c0 O b ω L₀).mem y = some (Sum.inl (b x))) (by
          intro y x x' h1 h2; rw [h1] at h2
          exact hb (Sum.inl.inj (Option.some.inj h2)))
      refine le_trans (Finset.card_le_card ?_) (hw.trans hU)
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨⟨y, hy, j, hj, hyj⟩, -⟩ := hx
      exact ⟨y, Finset.mem_biUnion.2 ⟨j, by simp [hj], List.mem_toFinset.2 hyj⟩, hy⟩
    · have : (Finset.univ.filter (fun x : Fin N₁ =>
          (∃ y, (c0 O b ω L₀).mem y = some (Sum.inl (b x)) ∧
            ∃ j : Fin T, j < t ∧ y ∈ rdsAt O b ω L₀ (JL J) j (.rd (J j))) ∧
          preBud O (b := b) ω L₀ J t ≤ Bd)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x _ hx; exact hB hx.2
      rw [this]; simp
  calc ∑ J : Fin T → Fin N₁, ∑ x : Fin N₁, (if (∃ y, (c0 O b ω L₀).mem y = some (Sum.inl (b x)) ∧
        ∃ j : Fin T, j < t ∧ y ∈ rdsAt O b ω L₀ (JL J) j (.rd (J j))) ∧
      preBud O (b := b) ω L₀ J t ≤ Bd then 1 else 0)
      ≤ ∑ _J : Fin T → Fin N₁, Bd := by
        apply Finset.sum_le_sum; intro J _
        rw [← Finset.card_filter]; exact hx J
    _ = N₁ ^ T * Bd := by simp

end WindowBounds

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

section WindowTail
variable {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) {b : Fin N₁ → B₁} {T : ℕ}
variable (P : Finset (Fin N₂))

/-- The set `SsetK` evaluated at the effective state reached after `Y`. -/
noncomputable def SY (ω : R) (L₀ Y : List (Op N₁ B₁)) : Finset (Fin N₁) :=
  SsetK O b P ω L₀ (O.configAfter ω (c0 O b ω L₀) Y).st
    (restrictP P (O.configAfter ω (c0 O b ω L₀) Y).mem)

noncomputable def hitsK (ω : R) (L₀ X : List (Op N₁ B₁)) (J : Fin T → Fin N₁) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => J t ∈ SY O (b := b) P ω L₀ (JL J ++ X))).card

/-- Admissible partition contents: `⊥` outside `P`, and only attack balls. -/
noncomputable def Madm (b : Fin N₁ → B₁) : Finset (Fin N₂ → Option (BBlock B₁ w₂)) :=
  Finset.univ.filter (fun M => ∀ y, (y ∉ P → M y = none) ∧
    ∀ β, M y = some (Sum.inl β) → ∃ i, b i = β)

/-- Encoding of admissible cell contents. -/
noncomputable def codeV (b : Fin N₁ → B₁) : Option (BBlock B₁ w₂) → Option (Fin N₁ ⊕ (Fin w₂ → Bool))
  | none => none
  | some (Sum.inr u) => some (Sum.inr u)
  | some (Sum.inl β) => if h : ∃ i, b i = β then some (Sum.inl (Classical.choose h)) else none

def decodeV (b : Fin N₁ → B₁) : Option (Fin N₁ ⊕ (Fin w₂ → Bool)) → Option (BBlock B₁ w₂)
  | none => none
  | some (Sum.inr u) => some (Sum.inr u)
  | some (Sum.inl i) => some (Sum.inl (b i))

theorem decode_codeV (b : Fin N₁ → B₁) (v : Option (BBlock B₁ w₂))
    (hv : ∀ β, v = some (Sum.inl β) → ∃ i, b i = β) : decodeV b (codeV b v) = v := by
  rcases v with _ | (β | u)
  · rfl
  · have hh : ∃ i, b i = β := hv β rfl
    simp only [codeV, dif_pos hh, decodeV]
    rw [Classical.choose_spec hh]
  · rfl

theorem card_Madm (b : Fin N₁ → B₁) :
    (Madm (w₂ := w₂) P b).card ≤ (N₁ + 2 ^ w₂ + 1) ^ P.card := by
  let f : (Fin N₂ → Option (BBlock B₁ w₂)) → (P → Option (Fin N₁ ⊕ (Fin w₂ → Bool))) :=
    fun M y => codeV b (M y)
  have hinj : Set.InjOn f (Madm (w₂ := w₂) P b) := by
    intro M hM M' hM' hf
    simp only [Madm, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hM hM'
    funext y
    by_cases hy : y ∈ P
    · have hfy := congrArg (decodeV b) (congrFun hf ⟨y, hy⟩)
      simp only [f] at hfy
      rwa [decode_codeV b _ (fun β h => (hM y).2 β h),
        decode_codeV b _ (fun β h => (hM' y).2 β h)] at hfy
    · rw [(hM y).1 hy, (hM' y).1 hy]
  have := Finset.card_le_card_of_injOn f (fun M _ => Finset.mem_univ (f M)) hinj
  refine this.trans (le_of_eq ?_)
  simp [Fintype.card_option, Fintype.card_sum]

theorem restrictP_mem_Madm (hbb : O.IsBallsInBins) (ω : R) (L : List (Op N₁ B₁))
    (hL : ∀ op ∈ L, ∃ a, op = Op.rd a) :
    restrictP P (O.configAfter ω O.initConfig (Wops b ++ L)).mem ∈ Madm (w₂ := w₂) P b := by
  simp only [Madm, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y
  refine ⟨fun hy => by simp [restrictP, hy], fun β hβ => ?_⟩
  by_contra hno
  push Not at hno
  have h0 := ballCount_foreign O b hbb ω L hL β hno
  have : 0 < ballCount (O.configAfter ω O.initConfig (Wops b ++ L)) β := by
    rw [ballCount_pos_iff]
    left; refine ⟨y, ?_⟩
    by_cases hy : y ∈ P
    · simpa [restrictP, hy] using hβ
    · simp [restrictP, hy] at hβ
  omega

/-- Pointwise split of the hits. -/
theorem sum_hitsK_le (ω : R) (L₀ X : List (Op N₁ B₁)) (u Bd : ℕ) :
    ∑ J : Fin T → Fin N₁, hitsK O (b := b) P ω L₀ X J ≤
      N₁ ^ T * u +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        Bd < budget O b ω L₀ (JL J ++ X))).card +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        N₁ < 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ∧
          budget O b ω L₀ (JL J ++ X) ≤ Bd)).card +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω L₀ X J)).card := by
  have hpt : ∀ J : Fin T → Fin N₁, hitsK O (b := b) P ω L₀ X J ≤ u +
      T * (if Bd < budget O b ω L₀ (JL J ++ X) then 1 else 0) +
      T * (if N₁ < 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ∧
          budget O b ω L₀ (JL J ++ X) ≤ Bd then 1 else 0) +
      T * (if 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω L₀ X J then 1 else 0) := by
    intro J
    have hT : hitsK O (b := b) P ω L₀ X J ≤ T := by
      unfold hitsK; exact (Finset.card_le_univ _).trans (by simp)
    by_cases h0 : Bd < budget O b ω L₀ (JL J ++ X)
    · simp only [h0, if_true]; omega
    · by_cases h1 : N₁ < 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card
      · have h0' : budget O b ω L₀ (JL J ++ X) ≤ Bd := by omega
        simp only [h1, h0', and_self, if_true]; omega
      · by_cases h2 : u ≤ hitsK O (b := b) P ω L₀ X J
        · have : 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ := by omega
          simp only [this, h2, and_self, if_true]; omega
        · omega
  refine (Finset.sum_le_sum (fun J _ => hpt J)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]
  simp

/-- Union bound over effective states plus the exponential-moment tail bound. -/
theorem card_tail_k (hbb : O.IsBallsInBins) (ω : R) (L₀ X : List (Op N₁ B₁))
    (hL₀ : ∀ op ∈ L₀, ∃ a, op = Op.rd a) (hX : ∀ op ∈ X, ∃ a, op = Op.rd a) (u : ℕ) :
    2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω L₀ X J)).card ≤
      Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card * (N₁ + N₁ / 20) ^ T := by
  set good := (Finset.univ ×ˢ Madm (w₂ := w₂) P b).filter
    (fun e : BState m r B₁ × (Fin N₂ → Option (BBlock B₁ w₂)) =>
      20 * (SsetK O b P ω L₀ e.1 e.2).card ≤ N₁)
  have hsub : Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω L₀ X J) ⊆
      good.biUnion (fun e => Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ SsetK O b P ω L₀ e.1 e.2)).card)) := by
    intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    have hadm : restrictP P (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).mem ∈
        Madm (w₂ := w₂) P b := by
      have := restrictP_mem_Madm O (b := b) P hbb ω (L₀ ++ (JL J ++ X))
        (rd_only_append _ _ hL₀ (rd_only_append _ _ (JL_rd J) hX))
      unfold c0
      rwa [← configAfter_append, List.append_assoc]
    refine Finset.mem_biUnion.2 ⟨((O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).st,
      restrictP P (O.configAfter ω (c0 O b ω L₀) (JL J ++ X)).mem), ?_, ?_⟩
    · simp only [good, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hadm, hJ.1⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hJ.2
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := good) (t := fun e => Finset.univ.filter
    (fun J : Fin T → Fin N₁ =>
      u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ SsetK O b P ω L₀ e.1 e.2)).card))
  have h3 : ∀ e ∈ good, 2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ SsetK O b P ω L₀ e.1 e.2)).card)).card ≤
      (N₁ + N₁ / 20) ^ T := by
    intro e he
    simp only [good, Finset.mem_filter] at he
    have hm := card_le_pow_markov (fun J : Fin T → Fin N₁ =>
      (Finset.univ.filter (fun t : Fin T => J t ∈ SsetK O b P ω L₀ e.1 e.2)).card) u
    have hs := sum_two_pow_hits (ι := Fin T) (SsetK O b P ω L₀ e.1 e.2)
    simp only [Fintype.card_fin] at hs
    rw [mul_comm]
    refine hm.trans (hs.le.trans ?_)
    apply Nat.pow_le_pow_left
    have : (SsetK O b P ω L₀ e.1 e.2).card ≤ N₁ / 20 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    omega
  have hgood : good.card ≤ Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card := by
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_univ]
  calc 2 ^ u * _ ≤ 2 ^ u * ∑ e ∈ good, (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ SsetK O b P ω L₀ e.1 e.2)).card)).card :=
        Nat.mul_le_mul_left _ (h1.trans h2)
    _ = ∑ e ∈ good, 2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ SsetK O b P ω L₀ e.1 e.2)).card)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _e ∈ good, (N₁ + N₁ / 20) ^ T := Finset.sum_le_sum h3
    _ = good.card * (N₁ + N₁ / 20) ^ T := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hgood

/-- `|SY| ≤ budget + #failures`. -/
theorem card_SY_le (hbb : O.IsBallsInBins) (hb : Function.Injective b) (hP : PartP O P)
    (ω : R) (L₀ Y : List (Op N₁ B₁))
    (hL₀ : ∀ op ∈ L₀, ∃ a, op = Op.rd a) (hY : ∀ op ∈ Y, ∃ a, op = Op.rd a) :
    (SY O (b := b) P ω L₀ Y).card ≤ budget O b ω L₀ Y + (Finset.univ.filter (fun a : Fin N₁ =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ (L₀ ++ Y) ++ [Op.rd a]))).card := by
  set U := (Finset.univ : Finset (Fin Y.length)).biUnion
    (fun i => (rdsAt O b ω L₀ Y i Y[i]).toFinset)
  have hU : U.card ≤ budget O b ω L₀ Y :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun i _ => List.toFinset_card_le _))
  have hsub : SY O (b := b) P ω L₀ Y ⊆
      Finset.univ.filter (fun a : Fin N₁ => ∃ x ∈ U, (c0 O b ω L₀).mem x = some (Sum.inl (b a))) ∪
      Finset.univ.filter (fun a : Fin N₁ =>
        O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ (L₀ ++ Y) ++ [Op.rd a])) := by
    intro a ha
    rcases Sset_bad_k O b hbb hb P hP ω L₀ Y hL₀ hY a ha with ⟨x, hx, i, hi⟩ | h
    · apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, List.mem_toFinset.2 hi⟩, hx⟩
    · apply Finset.mem_union_right; simpa using h
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add_right
  refine le_trans ?_ hU
  exact card_witness_le _ (fun y a => (c0 O b ω L₀).mem y = some (Sum.inl (b a))) (by
    intro y x x' h1 h2; rw [h1] at h2
    exact hb (Sum.inl.inj (Option.some.inj h2)))

/-- Markov over `ω` for a fixed window. -/
theorem card_notG_k (hbb : O.IsBallsInBins) (hb : Function.Injective b) (hP : PartP O P)
    (L₀ Y : List (Op N₁ B₁))
    (hL₀ : ∀ op ∈ L₀, ∃ a, op = Op.rd a) (hY : ∀ op ∈ Y, ∃ a, op = Op.rd a)
    (Bd : ℕ) (hN : 0 < N₁) (hBd : 100 * Bd ≤ N₁)
    (hcor : ∀ a : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ (L₀ ++ Y) ++ [Op.rd a]))).card : ℝ) ≤
        0.001 * Fintype.card R) :
    ((Finset.univ.filter (fun ω : R => N₁ < 20 * (SY O (b := b) P ω L₀ Y).card ∧
      budget O b ω L₀ Y ≤ Bd)).card : ℝ) ≤ 0.025 * Fintype.card R := by
  set F : R → ℕ := fun ω => (Finset.univ.filter (fun a : Fin N₁ =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ (L₀ ++ Y) ++ [Op.rd a]))).card with hF
  have hsub : Finset.univ.filter (fun ω : R => N₁ < 20 * (SY O (b := b) P ω L₀ Y).card ∧
      budget O b ω L₀ Y ≤ Bd) ⊆ Finset.univ.filter (fun ω : R => N₁ < 25 * F ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have := card_SY_le O P hbb hb hP ω L₀ Y hL₀ hY
    simp only [hF]
    omega
  have hmk : (Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card * N₁ ≤ ∑ ω, 25 * F ω := by
    calc _ = ∑ ω ∈ Finset.univ.filter (fun ω : R => N₁ < 25 * F ω), N₁ := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : R => N₁ < 25 * F ω), 25 * F ω := by
          apply Finset.sum_le_sum; intro ω hω
          simp only [Finset.mem_filter] at hω; omega
      _ ≤ ∑ ω, 25 * F ω := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum : ∑ ω, F ω = ∑ a : Fin N₁, (Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ (L₀ ++ Y) ++ [Op.rd a]))).card :=
    sum_card_comm (fun ω a => O.failsFrom ω O.initConfig (fun _ => none)
      (Wops b ++ (L₀ ++ Y) ++ [Op.rd a]))
  rw [← Finset.mul_sum, hsum] at hmk
  have h1 : ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) * N₁ ≤
      25 * ∑ a : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ (L₀ ++ Y) ++ [Op.rd a]))).card : ℝ) := by
    exact_mod_cast hmk
  have h2 : ∑ a : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ (L₀ ++ Y) ++ [Op.rd a]))).card : ℝ) ≤
      N₁ * (0.001 * Fintype.card R) := by
    calc _ ≤ ∑ _a : Fin N₁, 0.001 * (Fintype.card R : ℝ) := Finset.sum_le_sum (fun a _ => hcor a)
      _ = _ := by simp
  have h3 := Finset.card_le_card hsub
  have hNr : (0:ℝ) < N₁ := by exact_mod_cast hN
  have h4 : ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) * N₁ ≤
      (0.025 * Fintype.card R) * N₁ := by nlinarith
  calc _ ≤ ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) := by exact_mod_cast h3
    _ ≤ _ := le_of_mul_le_mul_right h4 hNr

end WindowTail

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

theorem flatten_split2 {α : Type} (L : List (List α)) (i : ℕ) (h : i + 1 < L.length) :
    L.flatten = (L.take i).flatten ++ (L[i] ++ (L[i + 1] ++ (L.drop (i + 2)).flatten)) := by
  have e1 : L.drop i = L[i] :: L.drop (i + 1) := (List.getElem_cons_drop (h := by omega)).symm
  have e2 : L.drop (i + 1) = L[i + 1] :: L.drop (i + 2) := (List.getElem_cons_drop (h := h)).symm
  calc L.flatten = (L.take i ++ L.drop i).flatten := by rw [List.take_append_drop]
    _ = _ := by rw [e1, e2]; simp only [List.flatten_append, List.flatten_cons, List.append_assoc]

section Blocks
variable {B₁ : Type} [Fintype B₁] {N₁ : ℕ} {T M : ℕ}

def blocks (JJ : Fin M → Fin T → Fin N₁) : List (List (Op N₁ B₁)) :=
  List.ofFn (fun j => JL (B₁ := B₁) (JJ j))

def seqOf (b : Fin N₁ → B₁) (JJ : Fin M → Fin T → Fin N₁) : List (Op N₁ B₁) :=
  Wops b ++ (blocks (B₁ := B₁) JJ).flatten

def preL (JJ : Fin M → Fin T → Fin N₁) (n : ℕ) : List (Op N₁ B₁) :=
  ((blocks (B₁ := B₁) JJ).take n).flatten

def restL (JJ : Fin M → Fin T → Fin N₁) (n : ℕ) : List (Op N₁ B₁) :=
  ((blocks (B₁ := B₁) JJ).drop n).flatten

theorem blocks_rd (JJ : Fin M → Fin T → Fin N₁) (L : List (List (Op N₁ B₁)))
    (hL : ∀ l ∈ L, l ∈ blocks (B₁ := B₁) JJ) : ∀ op ∈ L.flatten, ∃ a, op = Op.rd a := by
  intro op hop
  obtain ⟨l, hl, hop⟩ := List.mem_flatten.1 hop
  have := hL l hl
  simp only [blocks, List.mem_ofFn] at this
  obtain ⟨j, rfl⟩ := this
  exact JL_rd _ op hop

theorem preL_rd (JJ : Fin M → Fin T → Fin N₁) (n : ℕ) :
    ∀ op ∈ preL (B₁ := B₁) JJ n, ∃ a, op = Op.rd a :=
  blocks_rd JJ _ (fun l hl => List.mem_of_mem_take hl)

theorem restL_rd (JJ : Fin M → Fin T → Fin N₁) (n : ℕ) :
    ∀ op ∈ restL (B₁ := B₁) JJ n, ∃ a, op = Op.rd a :=
  blocks_rd JJ _ (fun l hl => List.mem_of_mem_drop hl)

theorem length_preL (JJ : Fin M → Fin T → Fin N₁) (n : ℕ) (hn : n ≤ M) :
    (preL (B₁ := B₁) JJ n).length = n * T := by
  unfold preL
  rw [List.length_flatten]
  have : ((blocks (B₁ := B₁) JJ).take n).map List.length =
      List.replicate ((blocks (B₁ := B₁) JJ).take n).length T := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have := List.mem_of_mem_take hl
    simp only [blocks, List.mem_ofFn] at this
    obtain ⟨j, rfl⟩ := this
    exact length_JL _
  rw [this, List.sum_replicate, smul_eq_mul]
  simp [blocks]; omega

theorem preL_congr (JJ JJ' : Fin M → Fin T → Fin N₁) (n : ℕ)
    (h : ∀ j : Fin M, j.val < n → JJ' j = JJ j) :
    preL (B₁ := B₁) JJ' n = preL (B₁ := B₁) JJ n := by
  unfold preL; congr 1
  apply List.ext_getElem
  · simp [blocks]
  · intro i h1 h2
    simp only [List.getElem_take, blocks, List.getElem_ofFn]
    simp only [List.length_take, blocks, List.length_ofFn] at h1
    rw [h]; simp; omega

theorem restL_congr (JJ JJ' : Fin M → Fin T → Fin N₁) (n : ℕ)
    (h : ∀ j : Fin M, n ≤ j.val → JJ' j = JJ j) :
    restL (B₁ := B₁) JJ' n = restL (B₁ := B₁) JJ n := by
  unfold restL; congr 1
  apply List.ext_getElem
  · simp [blocks]
  · intro i h1 h2
    simp only [List.getElem_drop, blocks, List.getElem_ofFn]
    (rw [h]) <;> simp

/-- Splitting the read blocks at window `i` (window block `i`, test block `i+1`). -/
theorem blocks_split (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) :
    (blocks (B₁ := B₁) JJ).flatten =
      preL (B₁ := B₁) JJ i ++ (JL (B₁ := B₁) (JJ i.castSucc) ++ (JL (B₁ := B₁) (JJ i.succ) ++
        restL (B₁ := B₁) JJ (i + 2))) := by
  have hi1 : (i : ℕ) + 1 < (blocks (B₁ := B₁) JJ).length := by simp [blocks]
  rw [flatten_split2 _ i hi1]
  have g1 : (blocks (B₁ := B₁) JJ)[(i : ℕ)] = JL (B₁ := B₁) (JJ i.castSucc) := by
    simp only [blocks, List.getElem_ofFn]; rfl
  have g2 : (blocks (B₁ := B₁) JJ)[(i : ℕ) + 1] = JL (B₁ := B₁) (JJ i.succ) := by
    simp only [blocks, List.getElem_ofFn]; rfl
  rw [g1, g2]; rfl

theorem JL_update_split (J : Fin T → Fin N₁) (t : Fin T) (a : Fin N₁) :
    JL (B₁ := B₁) (Function.update J t a) =
      (JL (B₁ := B₁) J).take t ++ Op.rd a :: (JL (B₁ := B₁) J).drop (t + 1) := by
  have ht : (t : ℕ) < (JL (B₁ := B₁) (Function.update J t a)).length := by simp [length_JL]
  conv_lhs => rw [list_split_at _ t ht]
  rw [JL_take_update J t a t le_rfl, JL_getElem]
  congr 2
  · simp
  · apply List.ext_getElem
    · simp [length_JL]
    · intro n h1 h2
      simp only [List.getElem_drop, JL_getElem]
      rw [Function.update_of_ne]
      intro h; have := congrArg Fin.val h; simp at this; omega

/-- The left-world data: test entry of block `i+1` replaced by entry `t` of block `i`. -/
def JJmod (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) :
    Fin (M + 1) → Fin T → Fin N₁ :=
  Function.update JJ i.succ (Function.update (JJ i.succ) t' (JJ i.castSucc t))

theorem seqOf_right (b : Fin N₁ → B₁) (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M)
    (t' : Fin T) :
    seqOf b JJ = Wops b ++ (preL (B₁ := B₁) JJ i ++ (JL (B₁ := B₁) (JJ i.castSucc) ++
      (JL (B₁ := B₁) (JJ i.succ)).take t')) ++ Op.rd (JJ i.succ t') ::
        ((JL (B₁ := B₁) (JJ i.succ)).drop (t' + 1) ++ restL (B₁ := B₁) JJ (i + 2)) := by
  unfold seqOf
  rw [blocks_split JJ i]
  have ht : (t' : ℕ) < (JL (B₁ := B₁) (JJ i.succ)).length := by simp [length_JL]
  rw [list_split_app _ t' ht, JL_getElem]
  simp

theorem seqOf_left (b : Fin N₁ → B₁) (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M)
    (t t' : Fin T) :
    seqOf b (JJmod JJ i t t') = Wops b ++ (preL (B₁ := B₁) JJ i ++ (JL (B₁ := B₁) (JJ i.castSucc) ++
      (JL (B₁ := B₁) (JJ i.succ)).take t')) ++ Op.rd (JJ i.castSucc t) ::
        ((JL (B₁ := B₁) (JJ i.succ)).drop (t' + 1) ++ restL (B₁ := B₁) JJ (i + 2)) := by
  have hne : i.castSucc ≠ i.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  unfold seqOf
  rw [blocks_split (JJmod JJ i t t') i]
  have e1 : preL (B₁ := B₁) (JJmod JJ i t t') i = preL (B₁ := B₁) JJ i := by
    apply preL_congr; intro j hj
    unfold JJmod; rw [Function.update_of_ne]
    intro h; rw [h] at hj; simp at hj
  have e2 : JJmod JJ i t t' i.castSucc = JJ i.castSucc := by
    unfold JJmod; rw [Function.update_of_ne hne]
  have e3 : JJmod JJ i t t' i.succ = Function.update (JJ i.succ) t' (JJ i.castSucc t) := by
    unfold JJmod; rw [Function.update_self]
  have e4 : restL (B₁ := B₁) (JJmod JJ i t t') (i + 2) = restL (B₁ := B₁) JJ (i + 2) := by
    apply restL_congr; intro j hj
    unfold JJmod; rw [Function.update_of_ne]
    intro h; rw [h] at hj; simp at hj
  rw [e1, e2, e3, e4, JL_update_split]
  simp

end Blocks

section Trans
variable {k : ℕ} {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁)

theorem trans_window (ω : R) (L₀ Y Z : List (Op N₁ B₁)) (n : ℕ) (hn : n < Y.length) :
    ((O.transcript ω (Wops b ++ (L₀ ++ Y) ++ Z)).getD (N₁ + L₀.length + n) ([], [])).1 =
      rdsAt O b ω L₀ Y n Y[n] := by
  have hsplit : Wops b ++ (L₀ ++ Y) ++ Z = Wops b ++ (L₀ ++ Y.take n) ++ Y[n] :: (Y.drop (n + 1) ++ Z) := by
    simp only [List.append_assoc]
    rw [list_split_app Y n hn Z]
  rw [hsplit, trans_getD O ω _ _ _ _ (by simp [length_Wops]; omega)]
  rw [← cfgY_eq]; rfl

theorem trans_test (ω : R) (L₀ Y Z : List (Op N₁ B₁)) (op : Op N₁ B₁) :
    ((O.transcript ω (Wops b ++ (L₀ ++ Y) ++ op :: Z)).getD (N₁ + L₀.length + Y.length)
      ([], [])).1 =
      O.reads (O.configAfter ω (c0 O b ω L₀) Y).mem op (O.configAfter ω (c0 O b ω L₀) Y).st ω := by
  rw [trans_getD O ω _ _ _ _ (by simp [length_Wops]; omega)]
  unfold c0; simp only [← List.append_assoc, configAfter_append]

theorem sum_range_getD {α β : Type} [AddCommMonoid β] (f : α → β) (d : α) (l : List α) :
    ∑ n ∈ Finset.range l.length, f (l.getD n d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.sum_cons]
    rw [add_comm]

/-- Total physical reads recorded in the transcript are bounded by the amortized overhead. -/
theorem sum_reads_le [Fintype R] (p : ℝ) (hp : O.AmortizedOverhead p) (ω : R)
    (L : List (Op N₁ B₁)) :
    ((∑ n ∈ Finset.range L.length,
      ((O.transcript ω L).getD n ([], [])).1.length : ℕ) : ℝ) ≤ p * L.length := by
  have hlen : (O.transcript ω L).length = L.length := by
    simp [Scheme.transcript, length_runFrom]
  have h1 := sum_range_getD (fun e : List (Fin N₂) × List (Fin N₂) => e.1.length) ([], [])
    (O.transcript ω L)
  rw [hlen] at h1
  rw [h1]
  refine le_trans ?_ (hp L ω)
  exact_mod_cast List.sum_le_sum (fun e _ => Nat.le_add_right _ _)

end Trans

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

/-- Block averaging: re-randomize one block. -/
theorem block_avg {M T N₁ : ℕ} (c : Fin M) (f : (Fin M → Fin T → Fin N₁) → ℕ) :
    N₁ ^ T * ∑ JJ : Fin M → Fin T → Fin N₁, f JJ =
      ∑ JJ : Fin M → Fin T → Fin N₁, ∑ J : Fin T → Fin N₁, f (Function.update JJ c J) := by
  rw [sum_update_coord c f]; simp

theorem index_sum_le (g : ℕ → ℕ) (c a T : ℕ) (M : ℕ) :
    ∑ i ∈ Finset.range M, ∑ t ∈ Finset.range T, g (c + (i + a) * T + t) ≤
      ∑ n ∈ Finset.range (c + (M + a) * T), g n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h : c + (M + 1 + a) * T = (c + (M + a) * T) + T := by ring
    rw [h, Finset.sum_range_add]
    exact Nat.add_le_add ih (le_of_eq rfl)

/-- Number of physical reads recorded at index `n`. -/
def Gr {N₂ : ℕ} (tr : List (List (Fin N₂) × List (Fin N₂))) (n : ℕ) : ℕ :=
  ((tr.getD n ([], [])).1).length

section Parts
variable {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁) {T M : ℕ}

/-- Queries of the block adversary. -/
def qsB (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) : List (QPair N₁ B₁) :=
  (List.finRange N₁).map (fun a => QPair.wr a (b a) a (b a)) ++
    (List.ofFn (fun j => List.ofFn (fun q => QPair.rd (JJmod JJ i t t' j q) (JJ j q)))).flatten

theorem qsB_pick (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) (β : Bool) :
    (qsB b JJ i t t').map (fun q => q.pick β) =
      seqOf b (if β then JJ else JJmod JJ i t t') := by
  cases β <;> simp [qsB, seqOf, blocks, JL, Wops, QPair.pick, List.map_flatten, List.map_ofFn,
    Function.comp_def]

/-- The guess of the block adversary. -/
def guessW (N₁ T : ℕ) {N₂ : ℕ} (i : ℕ) (t t' : ℕ) (tr : List (List (Fin N₂) × List (Fin N₂))) :
    Prop := guessT (N₁ + i * T) (T + t') t tr

theorem Rk_window (ω : R) (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (X Z : List (Op N₁ B₁))
    (op : Op N₁ B₁) (q : Fin T) :
    Rk (N₁ + i * T) (O.transcript ω (Wops b ++ (preL JJ i ++ (JL (JJ i.castSucc) ++ X)) ++ op :: Z)) q =
      rdsAt O b ω (preL JJ i) (JL (JJ i.castSucc)) q (.rd (JJ i.castSucc q)) := by
  have hl := length_preL (B₁ := B₁) JJ i (by omega)
  have hq : (q : ℕ) < (JL (B₁ := B₁) (JJ i.castSucc) ++ X).length := by
    simp [length_JL]; omega
  unfold Rk
  have := trans_window O b ω (preL JJ i) (JL (JJ i.castSucc) ++ X) (op :: Z) q hq
  rw [hl] at this
  rw [show N₁ + i * T + (q : ℕ) = N₁ + (i : ℕ) * T + q by ring, this]
  rw [List.getElem_append_left (by simp [length_JL]), JL_getElem]
  unfold rdsAt
  rw [cfgY_window O b ω _ X _ q (by omega)]

theorem Rk_test (ω : R) (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t' : Fin T)
    (Z : List (Op N₁ B₁)) (op : Op N₁ B₁) :
    Rk (N₁ + i * T) (O.transcript ω (Wops b ++ (preL JJ i ++ (JL (JJ i.castSucc) ++
      (JL (JJ i.succ)).take t')) ++ op :: Z)) (T + t') =
      O.reads (O.configAfter ω (c0 O b ω (preL JJ i)) (JL (JJ i.castSucc) ++
        (JL (JJ i.succ)).take t')).mem op
        (O.configAfter ω (c0 O b ω (preL JJ i)) (JL (JJ i.castSucc) ++
          (JL (JJ i.succ)).take t')).st ω := by
  have hl := length_preL (B₁ := B₁) JJ i (by omega)
  have hY : (JL (B₁ := B₁) (JJ i.castSucc) ++ (JL (B₁ := B₁) (JJ i.succ)).take t').length =
      T + t' := by simp [length_JL] <;> omega
  unfold Rk
  have := trans_test O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') Z op
  rw [hl, hY] at this
  rw [show N₁ + i * T + (T + (t' : ℕ)) = N₁ + (i : ℕ) * T + (T + t') by ring, this]

/-- Budget of a prefix of the right-world window, as a transcript sum. -/
theorem budget_eq (ω : R) (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (Y Z : List (Op N₁ B₁))
    (h : seqOf b JJ = Wops b ++ (preL JJ i ++ Y) ++ Z) :
    budget O b ω (preL JJ i) Y =
      ∑ n ∈ Finset.range Y.length, Gr (O.transcript ω (seqOf b JJ)) (N₁ + i * T + n) := by
  have hl := length_preL (B₁ := B₁) JJ i (by omega)
  unfold budget
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro n _
  rw [Gr, h, ← hl, trans_window O b ω (preL JJ i) Y Z n n.isLt]; rfl

end Parts

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

/-- Right world with a general test index. -/
theorem card_not_guess_le' {N₂ : ℕ} (N T T' p : ℕ) (tr : List (List (Fin N₂) × List (Fin N₂)))
    (hlen : (Rk N tr T').length ≤ p) :
    (Finset.univ.filter (fun t : Fin T => ¬ guessT N T' t tr)).card ≤ p := by
  have heq : Finset.univ.filter (fun t : Fin T => ¬ guessT N T' t tr) =
      Finset.univ.filter (fun t : Fin T => ∃ a ∈ (Rk N tr T').toFinset,
        a ∈ Rk N tr t ∧ ∀ k < (t : ℕ), a ∉ Rk N tr k) := by
    ext t; simp [guessT]
  rw [heq]
  have hw := card_witness_le (Rk N tr T').toFinset
    (fun a (t : Fin T) => a ∈ Rk N tr t ∧ ∀ k < (t : ℕ), a ∉ Rk N tr k) ?_
  · exact hw.trans ((List.toFinset_card_le _).trans hlen)
  intro a t t' h h'
  rcases lt_trichotomy (t : ℕ) t' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 t hlt)
  · exact Fin.ext heq
  · exact absurd h'.1 (h.2 t' hgt)

theorem sum4_swap {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {A : Type} [AddCommMonoid A] (f : α → β → γ → δ → A) :
    ∑ a, ∑ x, ∑ c, ∑ d, f a x c d = ∑ x, ∑ c, ∑ d, ∑ a, f a x c d := by
  calc _ = ∑ x, ∑ a, ∑ c, ∑ d, f a x c d := Finset.sum_comm
    _ = ∑ x, ∑ c, ∑ a, ∑ d, f a x c d := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

theorem sum3_swap' {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {A : Type} [AddCommMonoid A] (f : α → β → γ → A) :
    ∑ a, ∑ x, ∑ c, f a x c = ∑ x, ∑ c, ∑ a, f a x c := by
  calc _ = ∑ x, ∑ a, ∑ c, f a x c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem card_filter_le_five {Ω : Type} [Fintype Ω] (G E1 E2 E3 E4 E5 : Ω → Prop)
    [DecidablePred G] [DecidablePred E1] [DecidablePred E2] [DecidablePred E3]
    [DecidablePred E4] [DecidablePred E5]
    (h : ∀ ω, G ω → E1 ω ∨ E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω) :
    (Finset.univ.filter G).card ≤ (Finset.univ.filter E1).card + (Finset.univ.filter E2).card +
      (Finset.univ.filter E3).card + (Finset.univ.filter E4).card +
      (Finset.univ.filter E5).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro ω _
  by_cases hG : G ω
  · rw [if_pos hG]
    rcases h ω hG with h1 | h1 | h1 | h1 | h1 <;> simp [h1] <;> omega
  · rw [if_neg hG]; exact Nat.zero_le _

theorem card_filter_and_const {α : Type} [Fintype α] (p : α → Prop) (q : Prop)
    [DecidablePred p] [Decidable q] :
    (Finset.univ.filter (fun a => p a ∧ q)).card =
      if q then (Finset.univ.filter p).card else 0 := by
  by_cases hq : q <;> simp [hq]

/-- Averaging over one block. -/
theorem avg_le {M T N₁ : ℕ} (hN : 0 < N₁) (c : Fin M) (g : (Fin M → Fin T → Fin N₁) → ℕ)
    (D B : ℕ) (hb : ∀ JJ, D * ∑ J : Fin T → Fin N₁, g (Function.update JJ c J) ≤ N₁ ^ T * B) :
    D * ∑ JJ, g JJ ≤ Fintype.card (Fin M → Fin T → Fin N₁) * B := by
  have h := block_avg c g
  have hpos : 0 < N₁ ^ T := pow_pos hN T
  have : N₁ ^ T * (D * ∑ JJ, g JJ) ≤ N₁ ^ T * (Fintype.card (Fin M → Fin T → Fin N₁) * B) := by
    calc N₁ ^ T * (D * ∑ JJ, g JJ) = D * (N₁ ^ T * ∑ JJ, g JJ) := by ring
      _ = ∑ JJ : Fin M → Fin T → Fin N₁, D * ∑ J : Fin T → Fin N₁, g (Function.update JJ c J) := by
          rw [h, Finset.mul_sum]
      _ ≤ ∑ _JJ : Fin M → Fin T → Fin N₁, N₁ ^ T * B := Finset.sum_le_sum (fun JJ _ => hb JJ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  exact Nat.le_of_mul_le_mul_left this hpos

section AmortLemmas
variable {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁) {T M : ℕ}

theorem preL_update_cast (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (J : Fin T → Fin N₁) :
    preL (B₁ := B₁) (Function.update JJ i.castSucc J) i = preL (B₁ := B₁) JJ i := by
  apply preL_congr; intro j hj
  rw [Function.update_of_ne]
  intro h; rw [h] at hj; simp at hj

theorem update_cast_succ (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (J : Fin T → Fin N₁) :
    Function.update JJ i.castSucc J i.succ = JJ i.succ := by
  rw [Function.update_of_ne]
  intro h; have := congrArg Fin.val h; simp at this

theorem length_seqOf (JJ : Fin (M + 1) → Fin T → Fin N₁) :
    (seqOf b JJ).length = N₁ + (M + 1) * T := by
  have h := length_preL (B₁ := B₁) JJ (M + 1) le_rfl
  unfold preL at h
  rw [List.take_of_length_le (by simp [blocks])] at h
  unfold seqOf
  rw [List.length_append, length_Wops, h]

theorem preBud_le_budget (ω : R) (L₀ X : List (Op N₁ B₁)) (J : Fin T → Fin N₁) (t : Fin T) :
    preBud O (b := b) ω L₀ J t ≤ budget O b ω L₀ (JL J ++ X) := by
  unfold preBud budget
  have hlen : T ≤ (JL (B₁ := B₁) J ++ X).length := by simp [length_JL]
  set e : Fin T ↪ Fin (JL (B₁ := B₁) J ++ X).length := Fin.castLEEmb hlen
  have hterm : ∀ j : Fin T, (rdsAt O b ω L₀ (JL J) j (.rd (J j))).length =
      (rdsAt O b ω L₀ (JL J ++ X) (e j) (JL J ++ X)[e j]).length := by
    intro j
    have h1 : (e j : ℕ) = j := rfl
    have h2 : (JL (B₁ := B₁) J ++ X)[e j] = Op.rd (J j) := by
      show (JL (B₁ := B₁) J ++ X)[(j : ℕ)]'(by simp [length_JL]; omega) = _
      rw [List.getElem_append_left (by simp [length_JL]), JL_getElem]
    rw [h2, h1]
    unfold rdsAt
    rw [cfgY_window O b ω L₀ X J j (by omega)]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin T => j < t),
        (rdsAt O b ω L₀ (JL J) j (.rd (J j))).length
      = ∑ j ∈ Finset.univ.filter (fun j : Fin T => j < t),
        (rdsAt O b ω L₀ (JL J ++ X) (e j) (JL J ++ X)[e j]).length :=
        Finset.sum_congr rfl (fun j _ => hterm j)
    _ = ∑ y ∈ (Finset.univ.filter (fun j : Fin T => j < t)).map e,
        (rdsAt O b ω L₀ (JL J ++ X) y (JL J ++ X)[y]).length := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Left world, pointwise: the guess fires only on a bad event. -/
theorem left_pt (hbb : O.IsBallsInBins) (hb : Function.Injective b)
    (P : Finset (Fin N₂)) (hP : PartP O P) (ω : R)
    (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) (Bd : ℕ)
    (hg : guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b (JJmod JJ i t t')))) :
    O.failsFrom ω O.initConfig (fun _ => none) (seqOf b (JJmod JJ i t t')) ∨
    Bd < budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ∨
    ((∃ j, (c0 O b ω (preL JJ i)).st.2 j = some (b (JJ i.castSucc t))) ∨
      (∃ x ∈ P, (c0 O b ω (preL JJ i)).mem x = some (Sum.inl (b (JJ i.castSucc t))))) ∨
    ((∃ x, (c0 O b ω (preL JJ i)).mem x = some (Sum.inl (b (JJ i.castSucc t))) ∧
        ∃ j : Fin T, j < t ∧ x ∈ rdsAt O b ω (preL JJ i) (JL (JJ i.castSucc)) j
          (.rd (JJ i.castSucc j))) ∧
      preBud O (b := b) ω (preL JJ i) (JJ i.castSucc) t ≤ Bd) ∨
    (JJ i.castSucc t ∈ SY O (b := b) P ω (preL JJ i)
        (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ∧
      budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ≤ Bd) := by
  by_contra hcon
  simp only [not_or, not_and, not_lt] at hcon
  obtain ⟨n1, hbud, n2, n3, n4⟩ := hcon
  have h3 := fun h => n3 h ((preBud_le_budget O b ω _ _ _ t).trans hbud)
  have h4 := fun h => n4 h hbud
  rw [seqOf_left] at n1
  obtain ⟨x, hx, hxt, hxk⟩ := left_bad_k O b hbb hb P hP ω (preL JJ i)
    ((JL (JJ i.succ)).take t') _ (preL_rd JJ i)
    (fun op hop => JL_rd _ op (List.mem_of_mem_take hop)) (JJ i.castSucc) t n1 (by rw [not_or]; exact n2) h3 h4
  apply hg
  rw [seqOf_left]
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [Rk_test]; exact hx
  · rw [Rk_window]; exact hxt
  · intro q hq
    have hqT : q < T := by omega
    have := Rk_window O b ω JJ i ((JL (JJ i.succ)).take t')
      ((JL (JJ i.succ)).drop (t' + 1) ++ restL JJ (i + 2)) (.rd (JJ i.castSucc t)) ⟨q, hqT⟩
    simp only at this
    rw [this]
    exact hxk ⟨q, hqT⟩ hq

/-- Right world, per sequence and randomness. -/
theorem right_sum (ω : R) (JJ : Fin (M + 1) → Fin T → Fin N₁) :
    M * T * T ≤ ∑ i : Fin M, ∑ t' : Fin T, (Finset.univ.filter (fun t : Fin T =>
      guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card +
      ∑ n ∈ Finset.range (N₁ + (M + 1) * T), Gr (O.transcript ω (seqOf b JJ)) n := by
  set tr := O.transcript ω (seqOf b JJ)
  have hpt : ∀ (i : Fin M) (t' : Fin T), T ≤ (Finset.univ.filter (fun t : Fin T =>
      guessT (N₁ + i * T) (T + t') t tr)).card + Gr tr (N₁ + (i : ℕ) * T + (T + t')) := by
    intro i t'
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
      (fun t : Fin T => guessT (N₁ + i * T) (T + t') t tr)
    have h2 := card_not_guess_le' (N₁ + i * T) T (T + t') (Gr tr (N₁ + (i : ℕ) * T + (T + t')))
      tr le_rfl
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hidx : ∑ i : Fin M, ∑ t' : Fin T, Gr tr (N₁ + (i : ℕ) * T + (T + t')) ≤
      ∑ n ∈ Finset.range (N₁ + (M + 1) * T), Gr tr n := by
    have := index_sum_le (Gr tr) N₁ 1 T M
    rw [← Fin.sum_univ_eq_sum_range] at this
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl; intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro t' _
    congr 1; ring
  calc M * T * T = ∑ _i : Fin M, ∑ _t' : Fin T, T := by simp <;> ring
    _ ≤ ∑ i : Fin M, ∑ t' : Fin T, ((Finset.univ.filter (fun t : Fin T =>
          guessT (N₁ + i * T) (T + t') t tr)).card + Gr tr (N₁ + (i : ℕ) * T + (T + t'))) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun t' _ => hpt i t'))
    _ ≤ _ := by
        simp only [Finset.sum_add_distrib]
        exact Nat.add_le_add_left hidx _

/-- Budgets of all windows, per sequence and randomness. -/
theorem budget_sum (ω : R) (JJ : Fin (M + 1) → Fin T → Fin N₁) :
    ∑ i : Fin M, ∑ t' : Fin T,
      budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ≤
      2 * T * ∑ n ∈ Finset.range (N₁ + (M + 1) * T), Gr (O.transcript ω (seqOf b JJ)) n := by
  set tr := O.transcript ω (seqOf b JJ)
  set g : ℕ → ℕ := Gr tr
  set S := ∑ n ∈ Finset.range (N₁ + (M + 1) * T), g n
  have hwin : ∀ (i : Fin M) (t' : Fin T),
      budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ≤
      ∑ n ∈ Finset.range T, g (N₁ + ((i : ℕ) + 0) * T + n) +
        ∑ n ∈ Finset.range T, g (N₁ + ((i : ℕ) + 1) * T + n) := by
    intro i t'
    rw [budget_eq O b ω JJ i _ _ (seqOf_right b JJ i t')]
    have hY : (JL (B₁ := B₁) (JJ i.castSucc) ++ (JL (B₁ := B₁) (JJ i.succ)).take t').length =
        T + t' := by simp [length_JL] <;> omega
    rw [hY]
    calc ∑ n ∈ Finset.range (T + t'), g (N₁ + i * T + n)
        ≤ ∑ n ∈ Finset.range (T + T), g (N₁ + i * T + n) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = _ := by
          rw [Finset.sum_range_add]
          congr 1 <;> (apply Finset.sum_congr rfl; intro n _; (congr 1) <;> ring)
  have hA : ∀ a : ℕ, a ≤ 1 → ∑ i : Fin M, ∑ n ∈ Finset.range T, g (N₁ + ((i : ℕ) + a) * T + n) ≤ S := by
    intro a ha
    have := index_sum_le g N₁ a T M
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ t ∈ Finset.range T, g (N₁ + (i + a) * T + t))] at this
    refine this.trans (Finset.sum_le_sum_of_subset (Finset.range_mono ?_))
    have : (M + a) * T ≤ (M + 1) * T := Nat.mul_le_mul_right _ (by omega)
    omega
  calc _ ≤ ∑ i : Fin M, ∑ _t' : Fin T, (∑ n ∈ Finset.range T, g (N₁ + ((i : ℕ) + 0) * T + n) +
        ∑ n ∈ Finset.range T, g (N₁ + ((i : ℕ) + 1) * T + n)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun t' _ => hwin i t'))
    _ = T * (∑ i : Fin M, ∑ n ∈ Finset.range T, g (N₁ + ((i : ℕ) + 0) * T + n) +
        ∑ i : Fin M, ∑ n ∈ Finset.range T, g (N₁ + ((i : ℕ) + 1) * T + n)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ T * (S + S) := Nat.mul_le_mul_left _ (Nat.add_le_add (hA 0 (by omega)) (hA 1 le_rfl))
    _ = 2 * T * S := by ring

end AmortLemmas

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

section AmortAvg
variable {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁) {T M : ℕ}

theorem avg_E2 (hb : Function.Injective b) (hN : 0 < N₁) (P : Finset (Fin N₂)) (ω : R)
    (i : Fin M) (t : Fin T) :
    N₁ * (Finset.univ.filter (fun JJ : Fin (M + 1) → Fin T → Fin N₁ =>
      (∃ j, (c0 O b ω (preL JJ i)).st.2 j = some (b (JJ i.castSucc t))) ∨
      (∃ x ∈ P, (c0 O b ω (preL JJ i)).mem x = some (Sum.inl (b (JJ i.castSucc t)))))).card ≤
      Fintype.card (Fin (M + 1) → Fin T → Fin N₁) * (r + P.card) := by
  rw [Finset.card_filter]
  apply avg_le hN i.castSucc
  intro JJ
  simp only [preL_update_cast, Function.update_self]
  rw [← Finset.card_filter]
  exact card_E2_k O hb P ω (preL JJ i) t

theorem avg_E3 (hb : Function.Injective b) (hN : 0 < N₁) (ω : R) (i : Fin M) (t : Fin T)
    (Bd : ℕ) :
    N₁ * (Finset.univ.filter (fun JJ : Fin (M + 1) → Fin T → Fin N₁ =>
      (∃ x, (c0 O b ω (preL JJ i)).mem x = some (Sum.inl (b (JJ i.castSucc t))) ∧
        ∃ j : Fin T, j < t ∧ x ∈ rdsAt O b ω (preL JJ i) (JL (JJ i.castSucc)) j
          (.rd (JJ i.castSucc j))) ∧
      preBud O (b := b) ω (preL JJ i) (JJ i.castSucc) t ≤ Bd)).card ≤
      Fintype.card (Fin (M + 1) → Fin T → Fin N₁) * Bd := by
  rw [Finset.card_filter]
  apply avg_le hN i.castSucc
  intro JJ
  simp only [preL_update_cast, Function.update_self]
  rw [← Finset.card_filter]
  exact card_E3_k O hb ω (preL JJ i) t Bd

/-- Hits restricted to a small budget. -/
noncomputable def hh (P : Finset (Fin N₂)) (Bd : ℕ) (ω : R) (L₀ X : List (Op N₁ B₁))
    (J : Fin T → Fin N₁) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => J t ∈ SY O (b := b) P ω L₀ (JL J ++ X) ∧
    budget O b ω L₀ (JL J ++ X) ≤ Bd)).card

theorem sum_hh_le (P : Finset (Fin N₂)) (Bd : ℕ) (ω : R) (L₀ X : List (Op N₁ B₁)) (u : ℕ) :
    ∑ J : Fin T → Fin N₁, hh O b P Bd ω L₀ X J ≤
      N₁ ^ T * u +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        N₁ < 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ∧
          budget O b ω L₀ (JL J ++ X) ≤ Bd)).card +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω L₀ X J)).card := by
  have hpt : ∀ J : Fin T → Fin N₁, hh O b P Bd ω L₀ X J ≤ u +
      T * (if N₁ < 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ∧
          budget O b ω L₀ (JL J ++ X) ≤ Bd then 1 else 0) +
      T * (if 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω L₀ X J then 1 else 0) := by
    intro J
    have hT : hitsK O (b := b) P ω L₀ X J ≤ T := by
      unfold hitsK; exact (Finset.card_le_univ _).trans (by simp)
    have he : hh O b P Bd ω L₀ X J = if budget O b ω L₀ (JL J ++ X) ≤ Bd then
        hitsK O (b := b) P ω L₀ X J else 0 := by
      unfold hh hitsK; rw [card_filter_and_const]
    rw [he]
    by_cases h0 : budget O b ω L₀ (JL J ++ X) ≤ Bd
    · rw [if_pos h0]
      by_cases h1 : N₁ < 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card
      · simp only [h1, h0, and_self, if_true]; omega
      · by_cases h2 : u ≤ hitsK O (b := b) P ω L₀ X J
        · have : 20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ := by omega
          simp only [this, h2, and_self, if_true]; omega
        · omega
    · rw [if_neg h0]; omega
  refine (Finset.sum_le_sum (fun J _ => hpt J)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  simp

theorem card_G_k (hbb : O.IsBallsInBins) (P : Finset (Fin N₂)) (ω : R) (L₀ X : List (Op N₁ B₁))
    (hL₀ : ∀ op ∈ L₀, ∃ a, op = Op.rd a) (hX : ∀ op ∈ X, ∃ a, op = Op.rd a) (u : ℕ)
    (htail : (Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card : ℝ) * (21 / 20) ^ T ≤
      1 / 8 * 2 ^ u) :
    ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω L₀ X J)).card : ℝ) ≤ 1 / 8 * (N₁ : ℝ) ^ T := by
  have h := card_tail_k O (b := b) (T := T) P hbb ω L₀ X hL₀ hX u
  set Xc := (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (SY O (b := b) P ω L₀ (JL J ++ X)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω L₀ X J)).card with hXc
  set c := Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card with hc
  have hr : (2 : ℝ) ^ u * (Xc : ℝ) ≤ (c : ℝ) * ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T := by
    exact_mod_cast h
  have h20 : ((N₁ / 20 : ℕ) : ℝ) ≤ (N₁ : ℝ) / 20 := Nat.cast_div_le
  have hpow : ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T ≤ (21 / 20) ^ T * (N₁ : ℝ) ^ T := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (N₁ : ℝ) ^ T := by positivity
  have htail' : (c : ℝ) * (21 / 20) ^ T ≤ 1 / 8 * 2 ^ u := by rw [hc]; push_cast; exact htail
  have h3 : (2 : ℝ) ^ u * (Xc : ℝ) ≤ (2 : ℝ) ^ u * (1 / 8 * (N₁ : ℝ) ^ T) := by
    calc (2 : ℝ) ^ u * (Xc : ℝ) ≤ (c : ℝ) * ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T := hr
      _ ≤ (c : ℝ) * ((21 / 20) ^ T * (N₁ : ℝ) ^ T) := mul_le_mul_of_nonneg_left hpow hc0
      _ = ((c : ℝ) * (21 / 20) ^ T) * (N₁ : ℝ) ^ T := by ring
      _ ≤ (1 / 8 * 2 ^ u) * (N₁ : ℝ) ^ T := mul_le_mul_of_nonneg_right htail' hN0
      _ = (2 : ℝ) ^ u * (1 / 8 * (N₁ : ℝ) ^ T) := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- Bad event 4 summed over sequences and targets, for a fixed window and test position. -/
theorem avg_E4 (hbb : O.IsBallsInBins) (hb : Function.Injective b) (P : Finset (Fin N₂))
    (hP : PartP O P) (hN : 0 < N₁) (Bd u : ℕ) (h100 : 100 * Bd ≤ N₁)
    (hcount : ∀ ops, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) ops)).card : ℝ) ≤ 0.001 * Fintype.card R)
    (htail : (Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card : ℝ) * (21 / 20) ^ T ≤
      1 / 8 * 2 ^ u)
    (i : Fin M) (t' : Fin T) :
    ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ t : Fin T, ((Finset.univ.filter (fun ω : R =>
      JJ i.castSucc t ∈ SY O (b := b) P ω (preL JJ i)
        (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ∧
      budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ≤ Bd)).card : ℝ)
      ≤ Fintype.card (Fin (M + 1) → Fin T → Fin N₁) * Fintype.card R *
        (u + 0.025 * T + 1 / 8 * T) := by
  set Q := Fintype.card (Fin (M + 1) → Fin T → Fin N₁)
  set XJ : (Fin (M + 1) → Fin T → Fin N₁) → List (Op N₁ B₁) :=
    fun JJ => (JL (JJ i.succ)).take t'
  have hXrd : ∀ JJ : Fin (M + 1) → Fin T → Fin N₁, ∀ op ∈ XJ JJ, ∃ a, op = Op.rd a :=
    fun JJ op hop => JL_rd _ op (List.mem_of_mem_take hop)
  -- swap to sums over ω
  have hswap : ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ t : Fin T, (Finset.univ.filter (fun ω : R =>
      JJ i.castSucc t ∈ SY O (b := b) P ω (preL JJ i) (JL (JJ i.castSucc) ++ XJ JJ) ∧
      budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ XJ JJ) ≤ Bd)).card =
      ∑ ω : R, ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
        hh O b P Bd ω (preL JJ i) (XJ JJ) (JJ i.castSucc) := by
    rw [Finset.sum_congr rfl (fun JJ _ => sum_card_comm (fun (t : Fin T) (ω : R) =>
      JJ i.castSucc t ∈ SY O (b := b) P ω (preL JJ i) (JL (JJ i.castSucc) ++ XJ JJ) ∧
      budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ XJ JJ) ≤ Bd))]
    rw [Finset.sum_comm]
    rfl
  -- block averaging, per ω
  have havg : ∀ ω : R, N₁ ^ T * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
      hh O b P Bd ω (preL JJ i) (XJ JJ) (JJ i.castSucc) =
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ J : Fin T → Fin N₁,
        hh O b P Bd ω (preL JJ i) (XJ JJ) J := by
    intro ω
    rw [block_avg i.castSucc]
    apply Finset.sum_congr rfl; intro JJ _
    apply Finset.sum_congr rfl; intro J _
    simp only [XJ, preL_update_cast, update_cast_succ, Function.update_self]
  set A : R → (Fin (M + 1) → Fin T → Fin N₁) → ℕ := fun ω JJ =>
    (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        N₁ < 20 * (SY O (b := b) P ω (preL JJ i) (JL J ++ XJ JJ)).card ∧
          budget O b ω (preL JJ i) (JL J ++ XJ JJ) ≤ Bd)).card with hA
  have hNT : (0 : ℝ) < (N₁ : ℝ) ^ T := by positivity
  have hpt : ∀ ω : R, ∀ JJ : Fin (M + 1) → Fin T → Fin N₁,
      ((∑ J : Fin T → Fin N₁, hh O b P Bd ω (preL JJ i) (XJ JJ) J : ℕ) : ℝ) ≤
        (N₁ : ℝ) ^ T * u + T * (A ω JJ : ℝ) + T * (1 / 8 * (N₁ : ℝ) ^ T) := by
    intro ω JJ
    have h1 := sum_hh_le O b P Bd ω (preL JJ i) (XJ JJ) u (T := T)
    have h2 := card_G_k O b hbb P ω (preL JJ i) (XJ JJ) (preL_rd JJ i) (hXrd JJ) u htail
    have h1r : ((∑ J : Fin T → Fin N₁, hh O b P Bd ω (preL JJ i) (XJ JJ) J : ℕ) : ℝ) ≤
        (N₁ : ℝ) ^ T * u + T * (A ω JJ : ℝ) + T * ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (SY O (b := b) P ω (preL JJ i) (JL J ++ XJ JJ)).card ≤ N₁ ∧
          u ≤ hitsK O (b := b) P ω (preL JJ i) (XJ JJ) J)).card : ℝ) := by
      exact_mod_cast h1
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h2 hT0]
  have hAsum : ∀ JJ : Fin (M + 1) → Fin T → Fin N₁,
      ∑ ω : R, (A ω JJ : ℝ) ≤ (N₁ : ℝ) ^ T * (0.025 * Fintype.card R) := by
    intro JJ
    have hs := sum_card_comm (fun (ω : R) (J : Fin T → Fin N₁) =>
        N₁ < 20 * (SY O (b := b) P ω (preL JJ i) (JL J ++ XJ JJ)).card ∧
          budget O b ω (preL JJ i) (JL J ++ XJ JJ) ≤ Bd)
    have hs' : ∑ ω : R, (A ω JJ : ℝ) = ∑ J : Fin T → Fin N₁, ((Finset.univ.filter (fun ω : R =>
        N₁ < 20 * (SY O (b := b) P ω (preL JJ i) (JL J ++ XJ JJ)).card ∧
          budget O b ω (preL JJ i) (JL J ++ XJ JJ) ≤ Bd)).card : ℝ) := by
      simp only [hA]; exact_mod_cast hs
    rw [hs']
    calc _ ≤ ∑ _J : Fin T → Fin N₁, 0.025 * (Fintype.card R : ℝ) := by
          apply Finset.sum_le_sum; intro J _
          exact card_notG_k O P hbb hb hP (preL JJ i) (JL J ++ XJ JJ) (preL_rd JJ i)
            (rd_only_append _ _ (JL_rd J) (hXrd JJ)) Bd hN h100 (fun a => hcount _)
      _ = _ := by simp
  -- combine
  have hmain : (N₁ : ℝ) ^ T * ∑ ω : R, ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
      (hh O b P Bd ω (preL JJ i) (XJ JJ) (JJ i.castSucc) : ℝ) ≤
      (N₁ : ℝ) ^ T * (Q * Fintype.card R * (u + 0.025 * T + 1 / 8 * T)) := by
    have e1 : (N₁ : ℝ) ^ T * ∑ ω : R, ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
        (hh O b P Bd ω (preL JJ i) (XJ JJ) (JJ i.castSucc) : ℝ) =
        ∑ ω : R, ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
          ((∑ J : Fin T → Fin N₁, hh O b P Bd ω (preL JJ i) (XJ JJ) J : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω _
      have := congrArg (fun n : ℕ => (n : ℝ)) (havg ω)
      push_cast at this ⊢; exact this
    rw [e1]
    calc _ ≤ ∑ ω : R, ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
          ((N₁ : ℝ) ^ T * u + T * (A ω JJ : ℝ) + T * (1 / 8 * (N₁ : ℝ) ^ T)) :=
          Finset.sum_le_sum (fun ω _ => Finset.sum_le_sum (fun JJ _ => hpt ω JJ))
      _ = Fintype.card R * (Q * ((N₁ : ℝ) ^ T * u)) +
          T * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ ω : R, (A ω JJ : ℝ) +
          Fintype.card R * (Q * (T * (1 / 8 * (N₁ : ℝ) ^ T))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun ω JJ => (A ω JJ : ℝ))]
      _ ≤ Fintype.card R * (Q * ((N₁ : ℝ) ^ T * u)) +
          T * ∑ _JJ : Fin (M + 1) → Fin T → Fin N₁, (N₁ : ℝ) ^ T * (0.025 * Fintype.card R) +
          Fintype.card R * (Q * (T * (1 / 8 * (N₁ : ℝ) ^ T))) := by
          have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
          have := Finset.sum_le_sum (fun JJ (_ : JJ ∈ Finset.univ) => hAsum JJ)
          nlinarith [mul_le_mul_of_nonneg_left this hT0]
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Q]; ring
  have hfin := le_of_mul_le_mul_left hmain hNT
  have hcast : (∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ t : Fin T, ((Finset.univ.filter
      (fun ω : R => JJ i.castSucc t ∈ SY O (b := b) P ω (preL JJ i)
        (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ∧
      budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ≤ Bd)).card : ℝ)) =
      ∑ ω : R, ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
        (hh O b P Bd ω (preL JJ i) (XJ JJ) (JJ i.castSucc) : ℝ) := by
    exact_mod_cast hswap
  rw [hcast]; exact hfin

end AmortAvg

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

theorem markov_card {Ω : Type} [Fintype Ω] (f : Ω → ℕ) (Bd : ℕ) :
    Bd * (Finset.univ.filter (fun ω => Bd < f ω)).card ≤ ∑ ω, f ω := by
  rw [Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_le_sum; intro ω _
  split_ifs with h <;> omega

section Core
variable {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁) {T M : ℕ}

noncomputable def cRf (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) : ℕ :=
  (Finset.univ.filter (fun ω : R =>
    guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card

noncomputable def cLf (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) : ℕ :=
  (Finset.univ.filter (fun ω : R =>
    guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b (JJmod JJ i t t'))))).card

noncomputable def e1f (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) : ℕ :=
  (Finset.univ.filter (fun ω : R =>
    O.failsFrom ω O.initConfig (fun _ => none) (seqOf b (JJmod JJ i t t')))).card

noncomputable def e0f (Bd : ℕ) (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t' : Fin T) : ℕ :=
  (Finset.univ.filter (fun ω : R =>
    Bd < budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t'))).card

noncomputable def e2f (P : Finset (Fin N₂)) (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M)
    (t : Fin T) : ℕ :=
  (Finset.univ.filter (fun ω : R =>
    (∃ j, (c0 O b ω (preL JJ i)).st.2 j = some (b (JJ i.castSucc t))) ∨
    (∃ x ∈ P, (c0 O b ω (preL JJ i)).mem x = some (Sum.inl (b (JJ i.castSucc t)))))).card

noncomputable def e3f (Bd : ℕ) (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t : Fin T) : ℕ :=
  (Finset.univ.filter (fun ω : R =>
    (∃ x, (c0 O b ω (preL JJ i)).mem x = some (Sum.inl (b (JJ i.castSucc t))) ∧
      ∃ j : Fin T, j < t ∧ x ∈ rdsAt O b ω (preL JJ i) (JL (JJ i.castSucc)) j
        (.rd (JJ i.castSucc j))) ∧
    preBud O (b := b) ω (preL JJ i) (JJ i.castSucc) t ≤ Bd)).card

noncomputable def e4f (P : Finset (Fin N₂)) (Bd : ℕ) (JJ : Fin (M + 1) → Fin T → Fin N₁)
    (i : Fin M) (t t' : Fin T) : ℕ :=
  (Finset.univ.filter (fun ω : R =>
    JJ i.castSucc t ∈ SY O (b := b) P ω (preL JJ i)
      (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ∧
    budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') ≤ Bd)).card

theorem hGr_le (p : ℝ) (hp : O.AmortizedOverhead p) (ω : R) (JJ : Fin (M + 1) → Fin T → Fin N₁) :
    ((∑ n ∈ Finset.range (N₁ + (M + 1) * T), Gr (O.transcript ω (seqOf b JJ)) n : ℕ) : ℝ) ≤
      p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T) := by
  have h2 := sum_reads_le O p hp ω (seqOf b JJ)
  rw [length_seqOf] at h2
  calc _ ≤ p * ((N₁ + (M + 1) * T : ℕ) : ℝ) := h2
    _ = _ := by push_cast; ring

theorem adv_le [Nonempty R] (hobl : ∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.15)
    (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) :
    (cRf O b JJ i t t' : ℝ) - cLf O b JJ i t t' ≤ 0.15 * Fintype.card R := by
  have hRpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have h := hobl ⟨qsB b JJ i t t', fun tr => guessT (N₁ + i * T) (T + t') t tr⟩
  unfold Scheme.oblAdv Scheme.oblProb prob at h
  simp only [qsB_pick, if_true, Bool.false_eq_true, if_false] at h
  rw [← sub_div, div_lt_iff₀ hRpos] at h
  exact le_of_lt h

theorem right_lem (p : ℝ) (hp : O.AmortizedOverhead p) :
    (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) * (Fintype.card R * (M * T * T)) -
      (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) *
        (Fintype.card R * (p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T))) ≤
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T,
        (cRf O b JJ i t t' : ℝ) := by
  have hJJ : ∀ JJ : Fin (M + 1) → Fin T → Fin N₁,
      (Fintype.card R : ℝ) * (M * T * T) - Fintype.card R * (p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T)) ≤
        ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T, (cRf O b JJ i t t' : ℝ) := by
    intro JJ
    have e : ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T, cRf O b JJ i t t' =
        ∑ ω : R, ∑ i : Fin M, ∑ t' : Fin T, (Finset.univ.filter (fun t : Fin T =>
          guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card := by
      rw [sum3_swap' (fun (ω : R) (i : Fin M) (t' : Fin T) => (Finset.univ.filter
        (fun t : Fin T => guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card)]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro t' _
      exact sum_card_comm (fun (t : Fin T) (ω : R) =>
        guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))
    have er : ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T, (cRf O b JJ i t t' : ℝ) =
        ∑ ω : R, ∑ i : Fin M, ∑ t' : Fin T, ((Finset.univ.filter (fun t : Fin T =>
          guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card : ℝ) := by
      exact_mod_cast e
    rw [er]
    have hω : ∀ ω : R, (M * T * T : ℝ) - p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T) ≤
        ∑ i : Fin M, ∑ t' : Fin T, ((Finset.univ.filter (fun t : Fin T =>
          guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card : ℝ) := by
      intro ω
      have h1 := right_sum O b ω JJ
      have h1r : ((M * T * T : ℕ) : ℝ) ≤ ((∑ i : Fin M, ∑ t' : Fin T,
          (Finset.univ.filter (fun t : Fin T =>
            guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card : ℕ) : ℝ) +
          ((∑ n ∈ Finset.range (N₁ + (M + 1) * T), Gr (O.transcript ω (seqOf b JJ)) n : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h2 := hGr_le O b p hp ω JJ
      have h3 : ((∑ i : Fin M, ∑ t' : Fin T, (Finset.univ.filter (fun t : Fin T =>
            guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card : ℕ) : ℝ) =
          ∑ i : Fin M, ∑ t' : Fin T, ((Finset.univ.filter (fun t : Fin T =>
            guessT (N₁ + i * T) (T + t') t (O.transcript ω (seqOf b JJ)))).card : ℝ) := by
        push_cast; rfl
      have h4 : ((M * T * T : ℕ) : ℝ) = (M : ℝ) * T * T := by push_cast; ring
      linarith
    calc (Fintype.card R : ℝ) * (M * T * T) - Fintype.card R * (p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T))
        = ∑ _ω : R, ((M * T * T : ℝ) - p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun ω _ => hω ω)
  calc _ = ∑ _JJ : Fin (M + 1) → Fin T → Fin N₁, ((Fintype.card R : ℝ) * (M * T * T) -
        Fintype.card R * (p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum (fun JJ _ => hJJ JJ)

theorem left_pt_card (hbb : O.IsBallsInBins) (hb : Function.Injective b)
    (P : Finset (Fin N₂)) (hP : PartP O P) (Bd : ℕ)
    (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t t' : Fin T) :
    cLf O b JJ i t t' ≤ e1f O b JJ i t t' + e0f O b Bd JJ i t' + e2f O b P JJ i t +
      e3f O b Bd JJ i t + e4f O b P Bd JJ i t t' := by
  unfold cLf e1f e0f e2f e3f e4f
  exact card_filter_le_five _ _ _ _ _ _
    (fun ω hω => left_pt O b hbb hb P hP ω JJ i t t' Bd hω)

theorem S1_le (hcount : ∀ ops, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) ops)).card : ℝ) ≤ 0.001 * Fintype.card R) :
    ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T,
      (e1f O b JJ i t t' : ℝ) ≤
      (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) * (M * (T * (T * (0.001 * Fintype.card R)))) := by
  calc _ ≤ ∑ _JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ _i : Fin M, ∑ _t' : Fin T, ∑ _t : Fin T,
        0.001 * (Fintype.card R : ℝ) := by
        apply Finset.sum_le_sum; intro JJ _
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro t' _
        apply Finset.sum_le_sum; intro t _
        exact hcount _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem S0_le (p : ℝ) (hp : O.AmortizedOverhead p) (Bd : ℕ) (hBd : 0 < Bd)
    (F2 : 2 * p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T) ≤ 0.07 * ((M : ℝ) * Bd)) :
    ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ _t : Fin T,
      (e0f O b Bd JJ i t' : ℝ) ≤
      (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) * (M * (T * (T * (0.07 * Fintype.card R)))) := by
  set Lr : ℝ := (N₁ : ℝ) + ((M : ℝ) + 1) * T with hLr
  have hBdr : (0 : ℝ) < Bd := by exact_mod_cast hBd
  have hJJ : ∀ JJ : Fin (M + 1) → Fin T → Fin N₁,
      (Bd : ℝ) * ∑ i : Fin M, ∑ t' : Fin T, (e0f O b Bd JJ i t' : ℝ) ≤
        Fintype.card R * (2 * T * (p * Lr)) := by
    intro JJ
    have hn : Bd * ∑ i : Fin M, ∑ t' : Fin T, e0f O b Bd JJ i t' ≤
        ∑ ω : R, 2 * T * ∑ n ∈ Finset.range (N₁ + (M + 1) * T),
          Gr (O.transcript ω (seqOf b JJ)) n := by
      calc Bd * ∑ i : Fin M, ∑ t' : Fin T, e0f O b Bd JJ i t'
          = ∑ i : Fin M, ∑ t' : Fin T, Bd * e0f O b Bd JJ i t' := by
            simp only [Finset.mul_sum]
        _ ≤ ∑ i : Fin M, ∑ t' : Fin T, ∑ ω : R,
            budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro t' _
            exact markov_card (fun ω => budget O b ω (preL JJ i)
              (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t')) Bd
        _ = ∑ ω : R, ∑ i : Fin M, ∑ t' : Fin T,
            budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t') :=
            (sum3_swap' (fun (ω : R) (i : Fin M) (t' : Fin T) =>
              budget O b ω (preL JJ i) (JL (JJ i.castSucc) ++ (JL (JJ i.succ)).take t'))).symm
        _ ≤ _ := Finset.sum_le_sum (fun ω _ => budget_sum O b ω JJ)
    have hr : ((Bd * ∑ i : Fin M, ∑ t' : Fin T, e0f O b Bd JJ i t' : ℕ) : ℝ) ≤
        ((∑ ω : R, 2 * T * ∑ n ∈ Finset.range (N₁ + (M + 1) * T),
          Gr (O.transcript ω (seqOf b JJ)) n : ℕ) : ℝ) := by exact_mod_cast hn
    have hr2 : ((∑ ω : R, 2 * T * ∑ n ∈ Finset.range (N₁ + (M + 1) * T),
          Gr (O.transcript ω (seqOf b JJ)) n : ℕ) : ℝ) =
        ∑ ω : R, 2 * (T : ℝ) * ((∑ n ∈ Finset.range (N₁ + (M + 1) * T),
          Gr (O.transcript ω (seqOf b JJ)) n : ℕ) : ℝ) := by push_cast; rfl
    have hr1 : ((Bd * ∑ i : Fin M, ∑ t' : Fin T, e0f O b Bd JJ i t' : ℕ) : ℝ) =
        (Bd : ℝ) * ∑ i : Fin M, ∑ t' : Fin T, (e0f O b Bd JJ i t' : ℝ) := by push_cast; rfl
    rw [hr1, hr2] at hr
    refine hr.trans ?_
    calc ∑ ω : R, 2 * (T : ℝ) * ((∑ n ∈ Finset.range (N₁ + (M + 1) * T),
          Gr (O.transcript ω (seqOf b JJ)) n : ℕ) : ℝ)
        ≤ ∑ _ω : R, 2 * (T : ℝ) * (p * Lr) := by
          apply Finset.sum_le_sum; intro ω _
          have := hGr_le O b p hp ω JJ
          have hT0 : (0 : ℝ) ≤ 2 * T := by positivity
          exact mul_le_mul_of_nonneg_left this hT0
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0eq : ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ _t : Fin T,
      (e0f O b Bd JJ i t' : ℝ) = T * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
      ∑ i : Fin M, ∑ t' : Fin T, (e0f O b Bd JJ i t' : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [hS0eq]
  have hB : (Bd : ℝ) * (T * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
      ∑ i : Fin M, ∑ t' : Fin T, (e0f O b Bd JJ i t' : ℝ)) ≤
      (Bd : ℝ) * ((Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) *
        (M * (T * (T * (0.07 * Fintype.card R))))) := by
    calc (Bd : ℝ) * (T * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
          ∑ i : Fin M, ∑ t' : Fin T, (e0f O b Bd JJ i t' : ℝ))
        = T * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
          (Bd : ℝ) * ∑ i : Fin M, ∑ t' : Fin T, (e0f O b Bd JJ i t' : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl
          intro JJ _; ring
      _ ≤ T * ∑ _JJ : Fin (M + 1) → Fin T → Fin N₁, (Fintype.card R : ℝ) * (2 * T * (p * Lr)) := by
          have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun JJ _ => hJJ JJ)) hT0
      _ = T * ((Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) *
          (Fintype.card R * (T * (2 * p * Lr)))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ T * ((Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) *
          (Fintype.card R * (T * (0.07 * (M * Bd))))) := by
          have h0 : (0 : ℝ) ≤ T * ((Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) *
              (Fintype.card R * T)) := by positivity
          have := mul_le_mul_of_nonneg_left F2 h0
          nlinarith
      _ = (Bd : ℝ) * ((Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) *
          (M * (T * (T * (0.07 * Fintype.card R))))) := by ring
  exact le_of_mul_le_mul_left hB hBdr

end Core

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

section Final
variable {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁) {T M : ℕ}

theorem S2_le (hb : Function.Injective b) (hN : 0 < N₁) (P : Finset (Fin N₂))
    (F3 : ((r : ℝ) + P.card) ≤ 0.001 * N₁) :
    ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ _t' : Fin T, ∑ t : Fin T,
      (e2f O b P JJ i t : ℝ) ≤
      M * (T * (T * (0.001 * (Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ))))) := by
  have hNr : (0 : ℝ) < N₁ := by exact_mod_cast hN
  have hit : ∀ (i : Fin M) (t : Fin T),
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, (e2f O b P JJ i t : ℝ) ≤
        0.001 * (Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ)) := by
    intro i t
    have hn : N₁ * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, e2f O b P JJ i t ≤
        Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) * (r + P.card)) := by
      unfold e2f
      rw [sum_card_comm, Finset.mul_sum]
      calc _ ≤ ∑ _ω : R, Fintype.card (Fin (M + 1) → Fin T → Fin N₁) * (r + P.card) :=
            Finset.sum_le_sum (fun ω _ => avg_E2 O b hb hN P ω i t)
        _ = _ := by simp
    have hr : (N₁ : ℝ) * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, (e2f O b P JJ i t : ℝ) ≤
        Fintype.card R * ((Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) * ((r : ℝ) + P.card)) := by
      exact_mod_cast hn
    have : (N₁ : ℝ) * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, (e2f O b P JJ i t : ℝ) ≤
        (N₁ : ℝ) * (0.001 * (Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ))) := by
      refine hr.trans ?_
      have h0 : (0 : ℝ) ≤ Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_left F3 h0]
    exact le_of_mul_le_mul_left this hNr
  calc _ = ∑ i : Fin M, ∑ _t' : Fin T, ∑ t : Fin T,
        ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, (e2f O b P JJ i t : ℝ) :=
        sum4_swap (fun (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (_t' : Fin T)
          (t : Fin T) => (e2f O b P JJ i t : ℝ))
    _ ≤ ∑ _i : Fin M, ∑ _t' : Fin T, ∑ _t : Fin T,
        0.001 * (Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ)) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro t' _
        apply Finset.sum_le_sum; intro t _
        exact hit i t
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem S3_le (hb : Function.Injective b) (hN : 0 < N₁) (Bd : ℕ) (h100 : 100 * Bd ≤ N₁) :
    ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ _t' : Fin T, ∑ t : Fin T,
      (e3f O b Bd JJ i t : ℝ) ≤
      M * (T * (T * (0.01 * (Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ))))) := by
  have hNr : (0 : ℝ) < N₁ := by exact_mod_cast hN
  have hit : ∀ (i : Fin M) (t : Fin T),
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, (e3f O b Bd JJ i t : ℝ) ≤
        0.01 * (Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ)) := by
    intro i t
    have hn : N₁ * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, e3f O b Bd JJ i t ≤
        Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) * Bd) := by
      unfold e3f
      rw [sum_card_comm, Finset.mul_sum]
      calc _ ≤ ∑ _ω : R, Fintype.card (Fin (M + 1) → Fin T → Fin N₁) * Bd :=
            Finset.sum_le_sum (fun ω _ => avg_E3 O b hb hN ω i t Bd)
        _ = _ := by simp
    have hr : (N₁ : ℝ) * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, (e3f O b Bd JJ i t : ℝ) ≤
        Fintype.card R * ((Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) * (Bd : ℝ)) := by
      exact_mod_cast hn
    have h100r : 100 * (Bd : ℝ) ≤ N₁ := by exact_mod_cast h100
    have : (N₁ : ℝ) * ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, (e3f O b Bd JJ i t : ℝ) ≤
        (N₁ : ℝ) * (0.01 * (Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ))) := by
      refine hr.trans ?_
      have h0 : (0 : ℝ) ≤ Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_left h100r h0]
    exact le_of_mul_le_mul_left this hNr
  calc _ = ∑ i : Fin M, ∑ _t' : Fin T, ∑ t : Fin T,
        ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, (e3f O b Bd JJ i t : ℝ) :=
        sum4_swap (fun (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (_t' : Fin T)
          (t : Fin T) => (e3f O b Bd JJ i t : ℝ))
    _ ≤ ∑ _i : Fin M, ∑ _t' : Fin T, ∑ _t : Fin T,
        0.01 * (Fintype.card R * (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ)) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro t' _
        apply Finset.sum_le_sum; intro t _
        exact hit i t
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem S4_le (hbb : O.IsBallsInBins) (hb : Function.Injective b) (P : Finset (Fin N₂))
    (hP : PartP O P) (hN : 0 < N₁) (Bd u : ℕ) (h100 : 100 * Bd ≤ N₁)
    (hcount : ∀ ops, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) ops)).card : ℝ) ≤ 0.001 * Fintype.card R)
    (htail : (Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card : ℝ) * (21 / 20) ^ T ≤
      1 / 8 * 2 ^ u) :
    ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T,
      (e4f O b P Bd JJ i t t' : ℝ) ≤
      M * (T * ((Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) * Fintype.card R *
        (u + 0.025 * T + 1 / 8 * T))) := by
  calc _ = ∑ i : Fin M, ∑ t' : Fin T, ∑ JJ : Fin (M + 1) → Fin T → Fin N₁,
        ∑ t : Fin T, (e4f O b P Bd JJ i t t' : ℝ) :=
        sum3_swap' (fun (JJ : Fin (M + 1) → Fin T → Fin N₁) (i : Fin M) (t' : Fin T) =>
          ∑ t : Fin T, (e4f O b P Bd JJ i t t' : ℝ))
    _ ≤ ∑ _i : Fin M, ∑ _t' : Fin T, (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) *
        Fintype.card R * (u + 0.025 * T + 1 / 8 * T) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro t' _
        exact avg_E4 O b hbb hb P hP hN Bd u h100 hcount htail i t'
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Final

theorem amort_core {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R]
    {N₁ N₂ m r w₂ : ℕ} (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (b : Fin N₁ → B₁) (hb : Function.Injective b)
    (P : Finset (Fin N₂)) (hP : PartP O P) (p : ℝ) (hp : O.AmortizedOverhead p)
    (T M u Bd : ℕ) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N₁) (hBd : 0 < Bd)
    (h100 : 100 * Bd ≤ N₁)
    (hcount : ∀ ops, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) ops)).card : ℝ) ≤ 0.001 * Fintype.card R)
    (hobl : ∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.15)
    (F1 : p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T) ≤ 0.001 * ((M : ℝ) * T * T))
    (F2 : 2 * p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T) ≤ 0.07 * ((M : ℝ) * Bd))
    (F3 : ((r : ℝ) + P.card) ≤ 0.001 * N₁) (F5 : 4 * u ≤ T)
    (htail : (Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card : ℝ) * (21 / 20) ^ T ≤
      1 / 8 * 2 ^ u) : False := by
  have hRpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hQpos : (0 : ℝ) < (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) := by
    have : 0 < Fintype.card (Fin (M + 1) → Fin T → Fin N₁) :=
      Fintype.card_pos_iff.2 ⟨fun _ _ => ⟨0, hN⟩⟩
    exact_mod_cast this
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  -- obliviousness
  have hOBL : ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T,
      (cRf O b JJ i t t' : ℝ) - ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M,
      ∑ t' : Fin T, ∑ t : Fin T, (cLf O b JJ i t t' : ℝ) ≤
      (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ) * (M * (T * (T * (0.15 * Fintype.card R)))) := by
    simp only [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ _JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ _i : Fin M, ∑ _t' : Fin T, ∑ _t : Fin T,
          0.15 * (Fintype.card R : ℝ) := by
          apply Finset.sum_le_sum; intro JJ _
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro t' _
          apply Finset.sum_le_sum; intro t _
          exact adv_le O b hobl JJ i t t'
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hRight := right_lem O b (M := M) (T := T) p hp
  have hLeft : ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T,
      (cLf O b JJ i t t' : ℝ) ≤
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T,
        (e1f O b JJ i t t' : ℝ) +
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ _t : Fin T,
        (e0f O b Bd JJ i t' : ℝ) +
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ _t' : Fin T, ∑ t : Fin T,
        (e2f O b P JJ i t : ℝ) +
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ _t' : Fin T, ∑ t : Fin T,
        (e3f O b Bd JJ i t : ℝ) +
      ∑ JJ : Fin (M + 1) → Fin T → Fin N₁, ∑ i : Fin M, ∑ t' : Fin T, ∑ t : Fin T,
        (e4f O b P Bd JJ i t t' : ℝ) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro JJ _
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro t' _
    apply Finset.sum_le_sum; intro t _
    exact_mod_cast left_pt_card O b hbb hb P hP Bd JJ i t t'
  have h1 := S1_le O b (M := M) (T := T) hcount
  have h0 := S0_le O b (M := M) (T := T) p hp Bd hBd F2
  have h2 := S2_le O b (M := M) (T := T) hb hN P F3
  have h3 := S3_le O b (M := M) (T := T) hb hN Bd h100
  have h4 := S4_le O b (M := M) (T := T) hbb hb P hP hN Bd u h100 hcount htail
  set Q : ℝ := (Fintype.card (Fin (M + 1) → Fin T → Fin N₁) : ℝ)
  set Rc : ℝ := (Fintype.card R : ℝ)
  have hu : (4 * u : ℝ) ≤ T := by exact_mod_cast F5
  have hK : 0 < Q * Rc * M * T * T := by positivity
  have hF1 : Q * (Rc * (p * ((N₁ : ℝ) + ((M : ℝ) + 1) * T))) ≤
      Q * (Rc * (0.001 * ((M : ℝ) * T * T))) := by
    have h0' : 0 ≤ Q * Rc := by positivity
    have := mul_le_mul_of_nonneg_left F1 h0'
    nlinarith
  have hU : (M : ℝ) * (T * (Q * Rc * u)) ≤ M * (T * (Q * Rc * (T / 4))) := by
    have h0' : (0 : ℝ) ≤ M * (T * (Q * Rc)) := by positivity
    have := mul_le_mul_of_nonneg_left (show (u : ℝ) ≤ T / 4 by linarith) h0'
    nlinarith
  nlinarith

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

/-- The tail term is small (inequality version). -/
theorem tail_real' (s : ℝ) (cS : ℕ) (hc : 0 < cS) (hs : Real.log cS ≤ s * Real.log 2)
    (T u : ℕ) (hu : T ≤ 4 * u + 3) (hsT : s ≤ ((T : ℝ) + 1) / 10 ^ 4) (hT : 10 ^ 6 ≤ T) :
    (cS : ℝ) * (21 / 20) ^ T ≤ 1 / 8 * 2 ^ u := by
  have hcpos : (0 : ℝ) < cS := by exact_mod_cast hc
  have hL : 0 < (cS : ℝ) * (21 / 20) ^ T := by positivity
  rw [← Real.log_le_log_iff hL (by positivity)]
  rw [Real.log_mul hcpos.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  have h8 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
    rw [show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [h8]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have h2120 : Real.log (21 / 20 : ℝ) ≤ 1 / 20 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 21 / 20 by norm_num); linarith
  have hTr : (10 : ℝ) ^ 6 ≤ T := by exact_mod_cast hT
  have hur : (T : ℝ) ≤ 4 * u + 3 := by exact_mod_cast hu
  have hlog2pos : 0 < Real.log 2 := by linarith
  have e1 : s * Real.log 2 ≤ ((T : ℝ) + 1) / 10 ^ 4 * Real.log 2 :=
    mul_le_mul_of_nonneg_right hsT hlog2pos.le
  have e2 : (T : ℝ) * Real.log (21 / 20) ≤ T * (1 / 20) :=
    mul_le_mul_of_nonneg_left h2120 (Nat.cast_nonneg _)
  have e3 : ((T : ℝ) - 3) / 4 * Real.log 2 ≤ (u : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog2pos.le
  have e4 : (T : ℝ) * 0.6931471803 ≤ T * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg _)
  have e5 : (T : ℝ) * Real.log 2 ≤ T * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2'.le (Nat.cast_nonneg _)
  nlinarith

/-- `log |Madm| ≤ |P| · log (N₁ + 2^w₂ + 1)`. -/
theorem log_card_Madm {B₁ : Type} [Fintype B₁] {N₁ N₂ w₂ : ℕ} (P : Finset (Fin N₂))
    (b : Fin N₁ → B₁) (h : 0 < (Madm (w₂ := w₂) P b).card) :
    Real.log (Madm (w₂ := w₂) P b).card ≤ P.card * Real.log ((N₁ : ℝ) + 2 ^ w₂ + 1) := by
  have h1 := card_Madm (w₂ := w₂) P b
  have h1r : ((Madm (w₂ := w₂) P b).card : ℝ) ≤ ((N₁ : ℝ) + 2 ^ w₂ + 1) ^ P.card := by
    exact_mod_cast h1
  have hpos : (0 : ℝ) < (Madm (w₂ := w₂) P b).card := by exact_mod_cast h
  calc Real.log (Madm (w₂ := w₂) P b).card ≤ Real.log (((N₁ : ℝ) + 2 ^ w₂ + 1) ^ P.card) :=
        Real.log_le_log hpos h1r
    _ = _ := by rw [Real.log_pow]

set_option maxHeartbeats 1000000 in
theorem amort_general {k : ℕ} {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R]
    {N₁ N₂ m r w₂ : ℕ} (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (hB : N₁ ≤ Fintype.card B₁) (hN30 : 30 * 10 ^ 6 ≤ N₁)
    (P : Finset (Fin N₂)) (hP : PartP O P)
    (p : ℝ) (hp : O.AmortizedOverhead p) (hp1 : 1 ≤ p)
    (hpC : p < 1 / 10 ^ 9 * Real.sqrt N₁)
    (hcor : ∀ ops, O.corAdv ops < 0.001)
    (hobl : ∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.15)
    (hps : p * (stateSize m r B₁ + P.card * Real.logb 2 ((N₁ : ℝ) + 2 ^ w₂ + 1)) <
      1 / 10 ^ 9 * N₁) : False := by
  ------------------------------------------------------------------ basic numerics
  have hNr0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hN30r : (30 * 10 ^ 6 : ℝ) ≤ N₁ := by exact_mod_cast hN30
  have hN : 0 < N₁ := by omega
  have hsq : p ^ 2 < 1 / 10 ^ 18 * N₁ := by
    have h0 : (0 : ℝ) ≤ p := by linarith
    have := pow_lt_pow_left₀ hpC h0 (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt hNr0] at this
    norm_num at this ⊢; linarith
  have hppos : (0 : ℝ) < p := by linarith
  set T := ⌊(N₁ : ℝ) / (10 ^ 4 * p)⌋₊ with hTdef
  have hT1 : (T : ℝ) ≤ (N₁ : ℝ) / (10 ^ 4 * p) := Nat.floor_le (by positivity)
  have hT2 : (N₁ : ℝ) / (10 ^ 4 * p) < T + 1 := Nat.lt_floor_add_one _
  have hT1' : 10 ^ 4 * p * T ≤ N₁ := by
    rw [le_div_iff₀ (by positivity)] at hT1; linarith
  have hT2' : (N₁ : ℝ) < 10 ^ 4 * p * (T + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hT2; linarith
  have hTp : (10 : ℝ) ^ 14 * p < T + 1 := by
    have h1 : (10 : ℝ) ^ 18 * p ^ 2 < 10 ^ 4 * p * (T + 1) := by nlinarith
    have h2 : (10 ^ 4 * p) * ((10 : ℝ) ^ 14 * p) < (10 ^ 4 * p) * (T + 1) := by nlinarith
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  have hTbig : 10 ^ 6 ≤ T := by
    have : (10 : ℝ) ^ 6 ≤ T := by nlinarith
    exact_mod_cast this
  have hTr : (10 : ℝ) ^ 6 ≤ T := by exact_mod_cast hTbig
  have hT0 : 0 < T := by omega
  have hp3 : 3000 * p ≤ T := by nlinarith
  set u := T / 4 with hudef
  have hu1 : 4 * u ≤ T := by omega
  have hu2 : T ≤ 4 * u + 3 := by omega
  set Bd := N₁ / 100 with hBddef
  have hBd0 : 0 < Bd := by omega
  have h100 : 100 * Bd ≤ N₁ := by omega
  have hBd2 : N₁ < 100 * (Bd + 1) := by omega
  have hBd2r : (N₁ : ℝ) < 100 * ((Bd : ℝ) + 1) := by exact_mod_cast hBd2
  ------------------------------------------------------------------ F1, F2
  have hN1 : (1 : ℝ) ≤ N₁ := by linarith
  have hlen : (N₁ : ℝ) + ((N₁ : ℝ) + 1) * T ≤ 3 * N₁ * T := by nlinarith
  have F1 : p * ((N₁ : ℝ) + ((N₁ : ℝ) + 1) * T) ≤ 0.001 * ((N₁ : ℝ) * T * T) := by
    have h1 : p * ((N₁ : ℝ) + ((N₁ : ℝ) + 1) * T) ≤ p * (3 * N₁ * T) :=
      mul_le_mul_of_nonneg_left hlen hppos.le
    have h2 : p * (3 * N₁ * T) ≤ 0.001 * ((N₁ : ℝ) * T * T) := by
      have : (0 : ℝ) ≤ N₁ * T := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hp3 this]
    linarith
  have F2 : 2 * p * ((N₁ : ℝ) + ((N₁ : ℝ) + 1) * T) ≤ 0.07 * ((N₁ : ℝ) * Bd) := by
    have h1 : 2 * p * ((N₁ : ℝ) + ((N₁ : ℝ) + 1) * T) ≤ 2 * p * (3 * N₁ * T) :=
      mul_le_mul_of_nonneg_left hlen (by linarith)
    have h2 : 2 * p * (3 * N₁ * T) ≤ 6 * N₁ * (N₁ / 10 ^ 4) := by
      have : (0 : ℝ) ≤ N₁ := hNr0
      nlinarith [mul_le_mul_of_nonneg_left hT1' this]
    have h3 : 6 * (N₁ : ℝ) * (N₁ / 10 ^ 4) ≤ 0.07 * ((N₁ : ℝ) * Bd) := by
      nlinarith [mul_le_mul_of_nonneg_left hBd2r.le hNr0]
    linarith
  ------------------------------------------------------------------ state size
  obtain ⟨hcS, hlogS, hrs⟩ := stateSize_facts m r B₁ (by omega)
  set s := stateSize m r B₁ with hsdef
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg r) hrs
  set X : ℝ := (N₁ : ℝ) + 2 ^ w₂ + 1 with hX
  have hX2 : (2 : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ 2 ^ w₂ := one_le_pow₀ (by norm_num)
    rw [hX]; linarith
  have hlogbX : 1 ≤ Real.logb 2 X := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hX2
  set se : ℝ := s + P.card * Real.logb 2 X with hse
  have hPle : (P.card : ℝ) ≤ P.card * Real.logb 2 X := by
    have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    nlinarith
  have hse0 : (r : ℝ) + P.card ≤ se := by rw [hse]; linarith
  have hseN : se < 1 / 10 ^ 9 * N₁ := by
    have : se ≤ p * se := by
      have : 0 ≤ se := by
        have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
        rw [hse]; nlinarith
      nlinarith
    linarith
  have hseT : se ≤ ((T : ℝ) + 1) / 10 ^ 4 := by
    have h1 : p * se < p * (((T : ℝ) + 1) / 10 ^ 4) := by nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left h1 hppos.le)
  have F3 : ((r : ℝ) + P.card) ≤ 0.001 * N₁ := by nlinarith
  ------------------------------------------------------------------ balls
  set e : Fin N₁ ↪ B₁ := (Fin.castLEEmb hB).trans (Fintype.equivFin B₁).symm.toEmbedding
  set b : Fin N₁ → B₁ := ⇑e with hbdef
  have hb : Function.Injective b := e.injective
  ------------------------------------------------------------------ tail
  have htail : (Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card : ℝ) * (21 / 20) ^ T ≤
      1 / 8 * 2 ^ u := by
    rcases Nat.eq_zero_or_pos (Madm (w₂ := w₂) P b).card with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_mul]; positivity
    · have hc : 0 < Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card :=
        Nat.mul_pos hcS hpos
      have hlog : Real.log ((Fintype.card (BState m r B₁) * (Madm (w₂ := w₂) P b).card : ℕ) : ℝ) ≤
          se * Real.log 2 := by
        push_cast
        rw [Real.log_mul (by exact_mod_cast hcS.ne') (by exact_mod_cast hpos.ne'), hlogS]
        have h1 := log_card_Madm (w₂ := w₂) P b hpos
        have h2 : Real.log X = Real.logb 2 X * Real.log 2 := by
          rw [Real.logb, div_mul_cancel₀]; exact (Real.log_pos (by norm_num)).ne'
        rw [hse]
        have : Real.log ((N₁ : ℝ) + 2 ^ w₂ + 1) = Real.log X := rfl
        rw [this, h2] at h1
        nlinarith
      have := tail_real' se _ hc hlog T u hu2 hseT hTbig
      push_cast at this; exact this
  ------------------------------------------------------------------ correctness counts
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hcount : ∀ ops, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) ops)).card : ℝ) ≤ 0.001 * Fintype.card R := by
    intro ops
    have h := hcor ops
    unfold Scheme.corAdv prob at h
    rw [div_lt_iff₀ hR] at h
    linarith
  exact amort_core O hbb b hb P hP p hp T N₁ u Bd hT0 hN hN hBd0 h100 hcount hobl
    F1 F2 F3 hu1 htail

end OneRoundORAM

open OneRoundORAM in
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R] (k N₁ N₂ m r ℓ : ℕ) (p : ℝ)
      (O : Scheme k B₁ (BBlock B₁ 0) (BState m r B₁) R N₁ N₂),
      O.IsBallsInBins → N₁ ≤ Fintype.card B₁ → 30 * 10 ^ 6 ≤ N₁ →
      O.AmortizedOverhead p → 1 ≤ p → p < C * Real.sqrt N₁ →
      O.PartitionRestricted ℓ →
      (∀ ops, O.corAdv ops < 0.001) →
      (∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.15) →
      C * N₁ ≤ p * (stateSize m r B₁ + ℓ * Real.logb 2 N₁) := by
  refine ⟨1 / (2 * 10 ^ 9), by norm_num, ?_⟩
  intro B₁ R _ _ _ k N₁ N₂ m r ℓ p O hbb hB hN hp hp1 hpC hPR hcor hobl
  obtain ⟨P, hPl, hP⟩ := hPR
  by_contra h
  push Not at h
  have hNr : (30 * 10 ^ 6 : ℝ) ≤ N₁ := by exact_mod_cast hN
  have hsq0 : 0 ≤ Real.sqrt N₁ := Real.sqrt_nonneg _
  have hpC' : p < 1 / 10 ^ 9 * Real.sqrt N₁ := by nlinarith
  obtain ⟨-, -, hrs⟩ := stateSize_facts m r B₁ (by omega)
  have hs0 : 0 ≤ stateSize m r B₁ := le_trans (Nat.cast_nonneg r) hrs
  have hlogN : 0 ≤ Real.logb 2 (N₁ : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlog : Real.logb 2 ((N₁ : ℝ) + 2 ^ 0 + 1) ≤ 2 * Real.logb 2 N₁ := by
    have h1 : (N₁ : ℝ) + 2 ^ 0 + 1 ≤ (N₁ : ℝ) ^ 2 := by nlinarith
    calc Real.logb 2 ((N₁ : ℝ) + 2 ^ 0 + 1) ≤ Real.logb 2 ((N₁ : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 2 * Real.logb 2 N₁ := by rw [Real.logb_pow]; push_cast; ring
  have hPl' : (P.card : ℝ) ≤ ℓ := by exact_mod_cast hPl
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hse : stateSize m r B₁ + P.card * Real.logb 2 ((N₁ : ℝ) + 2 ^ 0 + 1) ≤
      2 * (stateSize m r B₁ + ℓ * Real.logb 2 N₁) := by
    have h1 : (P.card : ℝ) * Real.logb 2 ((N₁ : ℝ) + 2 ^ 0 + 1) ≤ P.card * (2 * Real.logb 2 N₁) :=
      mul_le_mul_of_nonneg_left hlog hP0
    have h2 : (P.card : ℝ) * (2 * Real.logb 2 N₁) ≤ ℓ * (2 * Real.logb 2 N₁) :=
      mul_le_mul_of_nonneg_right hPl' (by positivity)
    nlinarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  exact amort_general O hbb hB hN P hP p hp hp1 hpC' hcor hobl (by
    have := mul_le_mul_of_nonneg_left hse hp0
    refine lt_of_le_of_lt this ?_
    linarith)

