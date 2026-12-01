-- Prove2me | solution 1 for OneRoundORAM.static_bounded
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:12:08.212495+00:00
-- url     : https://prove2.me/submissions/b24d94a9-19a5-4020-aa97-c4e7c9146e9a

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

theorem replicate_split {α : Type} (x : α) (j T : ℕ) (h : j ≤ T) :
    List.replicate (T + 1) x = List.replicate j x ++ x :: List.replicate (T - j) x := by
  rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega

theorem zip_pick {N₁ : ℕ} {B₁ : Type} (β : Bool) (l₁ l₂ : List (Fin N₁))
    (h : l₁.length = l₂.length) :
    (List.zipWith QPair.rd l₁ l₂).map (fun q : QPair N₁ B₁ => q.pick β) =
      (if β then l₂ else l₁).map Op.rd := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons x l ih =>
    cases l₂ with
    | nil => simp at h
    | cons y l₂ =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.length_cons] at h ⊢
      rw [ih l₂ (by omega)]
      cases β <;> simp [QPair.pick]

theorem static_bounded_aux {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R]
    (k N₁ N₂ m r w₂ p T : ℕ)
    (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (hst : O.IsStatic) (hB : N₁ ≤ Fintype.card B₁)
    (hp : O.WorstCaseOverhead p) (hT : (T : ℝ) ≤ Real.sqrt N₁)
    (hcor : ∀ ops : List (Op N₁ B₁), ops.length = N₁ + T + 1 → O.corAdv ops = 0)
    (hobl : ∀ A : OblAdversary N₁ N₂ B₁, A.queries.length = N₁ + T + 1 → O.oblAdv A = 0) :
    T ≤ 2 * p + r := by
  rcases Nat.eq_zero_or_pos T with hT0 | hT1
  · omega
  have hTN : T * T ≤ N₁ := by
    have h0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
    have := mul_le_mul hT hT h0 (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at this
    exact_mod_cast this
  have hN : 0 < N₁ := lt_of_lt_of_le (Nat.mul_pos hT1 hT1) hTN
  set e : Fin N₁ ↪ B₁ := (Fin.castLEEmb hB).trans (Fintype.equivFin B₁).symm.toEmbedding
  set b : Fin N₁ → B₁ := ⇑e with hbdef
  have hb : Function.Injective b := e.injective
  set z : Fin N₁ := ⟨0, hN⟩
  set W : List (Op N₁ B₁) := (List.finRange N₁).map (fun i => Op.wr i (b i)) with hW
  have hWlen : W.length = N₁ := by simp [hW]
  set left : List (Fin N₁) := List.replicate (T + 1) z
  set right : ℕ → Fin N₁ → List (Fin N₁) := fun t a =>
    List.replicate t z ++ a :: (List.replicate (T - 1 - t) z ++ [a]) with hright
  set ops : List (Fin N₁) → List (Op N₁ B₁) := fun L => W ++ L.map Op.rd with hops
  set S : List (List (Fin N₂) × List (Fin N₂)) → ℕ → List (Fin N₂) :=
    fun tr j => (tr.getD (N₁ + j) ([], [])).1 with hS
  set E : ℕ → List (List (Fin N₂) × List (Fin N₂)) → Prop :=
    fun t tr => ∃ x ∈ S tr T, x ∈ S tr t ∧ ∀ j < t, x ∉ S tr j with hE
  set cA : R → List (Op N₁ B₁) → Config (BState m r B₁) (BBlock B₁ w₂) N₂ :=
    fun ω l => O.configAfter ω O.initConfig l with hcA
  set Rz : R → ℕ → List (Fin N₂) := fun ω j =>
    O.reads (cA ω (W ++ List.replicate j (Op.rd z))).mem (Op.rd z)
      (cA ω (W ++ List.replicate j (Op.rd z))).st ω with hRz
  -- reads have length ≤ p
  have hRzlen : ∀ ω j, (Rz ω j).length ≤ p := fun ω j => hp.1 _ _ _ _
  -- transcript of the base sequence
  have hSleft : ∀ ω j, j ≤ T → S (O.transcript ω (ops left)) j = Rz ω j := by
    intro ω j hj
    have : ops left = (W ++ List.replicate j (Op.rd z)) ++ Op.rd z ::
        List.replicate (T - j) (Op.rd z) := by
      simp only [hops, left, replicate_split _ j T hj, List.map_append, List.map_cons, List.map_replicate, List.append_assoc]
    simp only [hS, this]
    rw [trans_getD O ω _ _ _ _ (by simp [hWlen])]
  have hrlen : ∀ t a, t < T → (right t a).length = T + 1 := by
    intro t a ht; simp [hright]; omega
  -- decomposition of the test sequence
  have hdecA : ∀ t a, t < T → ops (right t a) =
      (W ++ List.replicate t (Op.rd z)) ++ Op.rd a ::
        (List.replicate (T - 1 - t) (Op.rd z) ++ [Op.rd a]) := by
    intro t a ht; simp [hops, hright, List.map_replicate]
  have hdecB : ∀ t a, t < T → ops (right t a) =
      (W ++ List.replicate t (Op.rd z) ++ Op.rd a :: List.replicate (T - 1 - t) (Op.rd z)) ++
        Op.rd a :: [] := by
    intro t a ht; simp [hops, hright, List.map_replicate]
  have hdecC : ∀ t a j, j < t → t < T → ops (right t a) =
      (W ++ List.replicate j (Op.rd z)) ++ Op.rd z ::
        (List.replicate (t - 1 - j) (Op.rd z) ++ Op.rd a ::
          (List.replicate (T - 1 - t) (Op.rd z) ++ [Op.rd a])) := by
    intro t a j hj ht
    have := replicate_split (Op.rd (B := B₁) z) j (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at this
    simp [hops, hright, List.map_replicate, this]
  have hSrightC : ∀ ω t a j, j < t → t < T → S (O.transcript ω (ops (right t a))) j = Rz ω j := by
    intro ω t a j hj ht
    simp only [hS]; rw [hdecC t a j hj ht, trans_getD O ω _ _ _ _ (by simp [hWlen])]
  have hSrightA : ∀ ω t a, t < T → S (O.transcript ω (ops (right t a))) t =
      O.reads (cA ω (W ++ List.replicate t (Op.rd z))).mem (Op.rd a)
        (cA ω (W ++ List.replicate t (Op.rd z))).st ω := by
    intro ω t a ht
    simp only [hS]; rw [hdecA t a ht, trans_getD O ω _ _ _ _ (by simp [hWlen])]
  have hSrightB : ∀ ω t a, t < T → S (O.transcript ω (ops (right t a))) T =
      O.reads (cA ω (W ++ List.replicate t (Op.rd z) ++ Op.rd a ::
          List.replicate (T - 1 - t) (Op.rd z))).mem (Op.rd a)
        (cA ω (W ++ List.replicate t (Op.rd z) ++ Op.rd a ::
          List.replicate (T - 1 - t) (Op.rd z))).st ω := by
    intro ω t a ht
    simp only [hS]; rw [hdecB t a ht, trans_getD O ω _ _ _ _ (by simp [hWlen]; omega)]
  -- correctness of the test sequences
  have hnf : ∀ ω t a, t < T → ¬ O.failsFrom ω O.initConfig (fun _ => none) (ops (right t a)) := by
    intro ω t a ht
    have h0 := hcor (ops (right t a)) (by simp [hops, hWlen, hrlen t a ht]; omega)
    exact prob_eq_zero _ h0 ω
  have hideal : ∀ L : List (Op N₁ B₁), (∀ op ∈ L, ∃ a, op = Op.rd a) →
      ∀ a, idealAfter (fun _ => none) (W ++ L) a = some (b a) := by
    intro L hL a
    rw [idealAfter_append, idealAfter_rds _ L hL, hW, idealAfter_writes]
    simp
  have hrdsA : ∀ t (a : Fin N₁), ∀ op ∈ List.replicate t (Op.rd (B := B₁) z), ∃ a, op = Op.rd a := by
    intro t a op hop; rw [List.mem_replicate] at hop; exact ⟨z, hop.2⟩
  have houtA : ∀ ω t a, t < T →
      (O.step ω (cA ω (W ++ List.replicate t (Op.rd z))) (Op.rd a)).1.1 = some (b a) := by
    intro ω t a ht
    have h := hnf ω t a ht
    rw [hdecA t a ht] at h
    have h2 := not_fails_append O ω _ _ _ _ h
    rw [not_fails_rd O ω _ _ a _ h2]
    exact hideal _ (hrdsA t a) a
  have houtB : ∀ ω t a, t < T →
      (O.step ω (cA ω (W ++ List.replicate t (Op.rd z) ++ Op.rd a ::
          List.replicate (T - 1 - t) (Op.rd z))) (Op.rd a)).1.1 = some (b a) := by
    intro ω t a ht
    have h := hnf ω t a ht
    rw [hdecB t a ht] at h
    have h2 := not_fails_append O ω _ _ _ _ h
    rw [not_fails_rd O ω _ _ a _ h2, List.append_assoc]
    refine hideal _ ?_ a
    intro op hop
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hop
    rcases hop with h | h | h
    · exact ⟨z, h.2⟩
    · exact ⟨a, h⟩
    · exact ⟨z, h.2⟩
  -- ball counts after the writes
  have hc0 : ∀ ω (a : Fin N₁), ballCount (cA ω W) (b a) ≤ 1 := by
    intro ω a
    have h := ballCount_configAfter_le O hbb ω (b a) O.initConfig W
    rw [ballCount_init O hbb, zero_add] at h
    refine h.trans ?_
    rw [hW, List.countP_map]
    apply countP_le_one _ _ (List.nodup_finRange N₁)
    intro x _ y _ hx hy
    simp only [Function.comp, Op.ball, decide_eq_true_eq, Option.some.injEq] at hx hy
    exact hb (hx.trans hy.symm)
  have hreads : ∀ ω (L : List (Op N₁ B₁)), (∀ op ∈ L, ∃ a, op = Op.rd a) →
      (cA ω (W ++ L)).mem = (cA ω W).mem ∧ ∀ β, ballCount (cA ω (W ++ L)) β ≤ ballCount (cA ω W) β := by
    intro ω L hL
    simp only [hcA]; rw [configAfter_append]
    exact configAfter_rds O hbb hst ω _ L hL
  -- the main per-(ω,t) lower bound
  have hlow : ∀ ω t, t < T →
      N₁ ≤ (Finset.univ.filter (fun a => E t (O.transcript ω (ops (right t a))))).card + (r + t * p) := by
    intro ω t ht
    set c₀ := cA ω W
    set U : Finset (Fin N₂) := (Finset.range t).biUnion (fun j => (Rz ω j).toFinset)
    have hU : U.card ≤ t * p := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ j ∈ Finset.range t, (Rz ω j).toFinset.card ≤ ∑ j ∈ Finset.range t, p :=
            Finset.sum_le_sum (fun j _ => (List.toFinset_card_le _).trans (hRzlen ω j))
        _ = t * p := by simp
    set badR := Finset.univ.filter (fun a : Fin N₁ => ∃ j, c₀.st.2 j = some (b a))
    set badU := Finset.univ.filter (fun a : Fin N₁ => ∃ q ∈ U, c₀.mem q = some (Sum.inl (b a)))
    have hbadR : badR.card ≤ r := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr
        have : badR = ∅ := by
          ext a; simp [badR]
        simp [this]
      have := Finset.card_le_card_of_injOn (s := badR) (t := (Finset.univ : Finset (Fin r)))
        (fun a => if h : ∃ j, c₀.st.2 j = some (b a) then Classical.choose h else ⟨0, hr⟩) ?_ ?_
      · simpa using this
      · intro a _; simp
      · intro a ha a' ha' heq
        simp only [badR, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha ha'
        simp only [ha, ha', dite_true] at heq
        have h1 := Classical.choose_spec ha
        have h2 := Classical.choose_spec ha'
        rw [heq] at h1
        exact hb (Option.some.inj (h1.symm.trans h2))
    have hbadU : badU.card ≤ U.card := by
      have hsub : badU ⊆ U.biUnion (fun q => Finset.univ.filter
          (fun a : Fin N₁ => c₀.mem q = some (Sum.inl (b a)))) := by
        intro a ha
        simp only [badU, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨q, hq, hqa⟩ := ha
        exact Finset.mem_biUnion.2 ⟨q, hq, by simp [hqa]⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      calc ∑ q ∈ U, (Finset.univ.filter
            (fun a : Fin N₁ => c₀.mem q = some (Sum.inl (b a)))).card ≤ ∑ q ∈ U, 1 := by
            apply Finset.sum_le_sum; intro q _
            rw [Finset.card_le_one]
            intro x hx y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            have := hx.symm.trans hy
            simp only [Option.some.injEq, Sum.inl.injEq] at this
            exact hb this
        _ = U.card := by simp
    have hgood : ∀ a, a ∉ badR → a ∉ badU → E t (O.transcript ω (ops (right t a))) := by
      intro a haR haU
      simp only [badR, badU, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and] at haR haU
      have hA := houtA ω t a ht
      have hrA := hreads ω (List.replicate t (Op.rd z)) (hrdsA t a)
      have hpos := present O hbb ω _ a (b a) hA
      have hpos0 : 0 < ballCount c₀ (b a) := lt_of_lt_of_le hpos (hrA.2 _)
      rw [ballCount_pos_iff] at hpos0
      rcases hpos0 with ⟨q, hq⟩ | ⟨j, hj⟩
      swap
      · exact absurd hj (haR j)
      have hqU : q ∉ U := fun h => haU q h hq
      have hLB : ∀ op ∈ List.replicate t (Op.rd (B := B₁) z) ++ Op.rd a ::
          List.replicate (T - 1 - t) (Op.rd z), ∃ a, op = Op.rd a := by
        intro op hop
        simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hop
        rcases hop with h | h | h
        · exact ⟨z, h.2⟩
        · exact ⟨a, h⟩
        · exact ⟨z, h.2⟩
      have hrB := hreads ω _ hLB
      refine ⟨q, ?_, ?_, ?_⟩
      · rw [hSrightB ω t a ht]
        rw [← List.append_assoc] at hrB
        apply hit O hbb ω _ a (b a) q
        · rw [hrB.1]; exact hq
        · exact (hrB.2 _).trans (hc0 ω a)
        · exact houtB ω t a ht
      · rw [hSrightA ω t a ht]
        apply hit O hbb ω _ a (b a) q
        · rw [hrA.1]; exact hq
        · exact (hrA.2 _).trans (hc0 ω a)
        · exact hA
      · intro j hj hqj
        rw [hSrightC ω t a j hj ht] at hqj
        apply hqU
        simp only [U, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset]
        exact ⟨j, hj, hqj⟩
    have hsub : (Finset.univ : Finset (Fin N₁)) ⊆
        (Finset.univ.filter (fun a => E t (O.transcript ω (ops (right t a))))) ∪ (badR ∪ badU) := by
      intro a _
      by_cases h1 : a ∈ badR
      · simp [h1]
      by_cases h2 : a ∈ badU
      · simp [h2]
      simp [hgood a h1 h2]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    have h3 := Finset.card_union_le (Finset.univ.filter (fun a => E t (O.transcript ω (ops (right t a))))) (badR ∪ badU)
    have h4 := Finset.card_union_le badR badU
    omega
  -- obliviousness: each test sequence looks like the base sequence
  have hobl' : ∀ t a, t < T →
      (Finset.univ.filter (fun ω => E t (O.transcript ω (ops (right t a))))).card =
        (Finset.univ.filter (fun ω => E t (O.transcript ω (ops left)))).card := by
    intro t a ht
    set qW : List (QPair N₁ B₁) := (List.finRange N₁).map (fun i => QPair.wr i (b i) i (b i))
    let A : OblAdversary N₁ N₂ B₁ :=
      ⟨qW ++ List.zipWith QPair.rd left (right t a), E t⟩
    have hq : ∀ β : Bool, A.queries.map (fun q => q.pick β) = ops (if β then right t a else left) := by
      intro β
      simp only [A, List.map_append, hops]
      rw [zip_pick β left (right t a) (by simp [left, hrlen t a ht])]
      have hqW : qW.map (fun q => q.pick β) = W := by
        simp only [qW, hW, List.map_map]; congr 1; funext i; cases β <;> simp [QPair.pick]
      cases β <;> simp [hqW]
    have hlen : A.queries.length = N₁ + T + 1 := by
      simp [A, qW, left, hrlen t a ht]; omega
    have h0 := hobl A hlen
    unfold Scheme.oblAdv at h0
    have h1 : O.oblProb A true = O.oblProb A false := by linarith
    unfold Scheme.oblProb at h1
    rw [hq true, hq false] at h1
    simpa [A] using prob_eq_card _ _ h1
  -- per-ω upper bound on the number of fresh repeats
  have hup : ∀ ω, ((Finset.range T).filter (fun t => E t (O.transcript ω (ops left)))).card ≤ p := by
    intro ω
    set tr := O.transcript ω (ops left)
    have hlenT : (S tr T).length ≤ p := by rw [hSleft ω T le_rfl]; exact hRzlen ω T
    refine le_trans ?_ ((List.toFinset_card_le _).trans hlenT)
    have hsub : (Finset.range T).filter (fun t => E t tr) ⊆ (S tr T).toFinset.biUnion
        (fun x => (Finset.range T).filter (fun t => x ∈ S tr t ∧ ∀ j < t, x ∉ S tr j)) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨x, hx, hxt⟩ := ht.2
      exact Finset.mem_biUnion.2 ⟨x, List.mem_toFinset.2 hx, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht.1, hxt⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ x ∈ (S tr T).toFinset, ((Finset.range T).filter
          (fun t => x ∈ S tr t ∧ ∀ j < t, x ∉ S tr j)).card ≤ ∑ x ∈ (S tr T).toFinset, 1 := by
          apply Finset.sum_le_sum; intro x _
          rw [Finset.card_le_one]
          intro t ht t' ht'
          simp only [Finset.mem_filter, Finset.mem_range] at ht ht'
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact ht'.2.2 t hlt ht.2.1
          · exact ht.2.2 t' hlt ht'.2.1
      _ = _ := by simp
  -- double counting
  have hswap : ∀ (P : Fin N₁ → R → Prop),
      ∑ a, (Finset.univ.filter (fun ω => P a ω)).card =
        ∑ ω, (Finset.univ.filter (fun a => P a ω)).card := by
    intro P
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hswap2 : ∀ (P : ℕ → R → Prop),
      ∑ t ∈ Finset.range T, (Finset.univ.filter (fun ω => P t ω)).card =
        ∑ ω, ((Finset.range T).filter (fun t => P t ω)).card := by
    intro P
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  set cR := Fintype.card R
  have hcR : 0 < cR := Fintype.card_pos
  have hT_each : ∀ t ∈ Finset.range T,
      cR * N₁ ≤ (Finset.univ.filter (fun ω => E t (O.transcript ω (ops left)))).card * N₁ +
        cR * (r + t * p) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h1 : (Finset.univ.filter (fun ω => E t (O.transcript ω (ops left)))).card * N₁ =
        ∑ a, (Finset.univ.filter (fun ω => E t (O.transcript ω (ops (right t a))))).card := by
      rw [Finset.sum_congr rfl (fun a _ => hobl' t a ht)]
      simp [mul_comm]
    have h2 : ∑ a, (Finset.univ.filter (fun ω => E t (O.transcript ω (ops (right t a))))).card =
        ∑ ω, (Finset.univ.filter (fun a => E t (O.transcript ω (ops (right t a))))).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [h1, h2]
    calc cR * N₁ = ∑ _ω : R, N₁ := by simp [cR]
      _ ≤ ∑ ω : R, ((Finset.univ.filter (fun a => E t (O.transcript ω (ops (right t a))))).card +
            (r + t * p)) := Finset.sum_le_sum (fun ω _ => hlow ω t ht)
      _ = _ := by rw [Finset.sum_add_distrib]; simp [cR]
  have hsum := Finset.sum_le_sum hT_each
  have hL : ∑ t ∈ Finset.range T, cR * N₁ = T * (cR * N₁) := by simp
  have hRr : ∑ t ∈ Finset.range T,
      ((Finset.univ.filter (fun ω => E t (O.transcript ω (ops left)))).card * N₁ + cR * (r + t * p)) =
      (∑ t ∈ Finset.range T, (Finset.univ.filter (fun ω => E t (O.transcript ω (ops left)))).card) * N₁
        + cR * (T * r + p * ∑ t ∈ Finset.range T, t) := by
    rw [Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.mul_sum (Finset.range T) (fun t => t) p]
    simp [mul_comm]
  rw [hL, hRr] at hsum
  have h3 : ∑ t ∈ Finset.range T, (Finset.univ.filter (fun ω => E t (O.transcript ω (ops left)))).card =
      ∑ ω, ((Finset.range T).filter (fun t => E t (O.transcript ω (ops left)))).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [h3] at hsum
  have hupS : ∑ ω : R, ((Finset.range T).filter (fun t => E t (O.transcript ω (ops left)))).card ≤
      cR * p := by
    calc _ ≤ ∑ _ω : R, p := Finset.sum_le_sum (fun ω _ => hup ω)
      _ = cR * p := by simp [cR]
  have hmain : T * N₁ ≤ p * N₁ + T * r + p * ∑ t ∈ Finset.range T, t := by
    have h2 : cR * (T * N₁) ≤ cR * (p * N₁ + T * r + p * ∑ t ∈ Finset.range T, t) := by
      have := Nat.mul_le_mul_right N₁ hupS
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 hcR
  have hs : (∑ t ∈ Finset.range T, t) * 2 + T = T * T := by
    rw [Finset.sum_range_id_mul_two]
    obtain ⟨u, rfl⟩ : ∃ u, T = u + 1 := ⟨T - 1, by omega⟩
    simp; ring
  exact arith N₁ p r T _ hmain hs hTN hT1

end OneRoundORAM

open OneRoundORAM in
theorem solution {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R]
    (k N₁ N₂ m r w₂ p T : ℕ)
    (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (hst : O.IsStatic) (hB : N₁ ≤ Fintype.card B₁)
    (hp : O.WorstCaseOverhead p) (hT : (T : ℝ) ≤ Real.sqrt N₁)
    (hcor : ∀ ops : List (Op N₁ B₁), ops.length = N₁ + T + 1 → O.corAdv ops = 0)
    (hobl : ∀ A : OblAdversary N₁ N₂ B₁, A.queries.length = N₁ + T + 1 → O.oblAdv A = 0) :
    T ≤ 2 * p + r :=
  static_bounded_aux k N₁ N₂ m r w₂ p T O hbb hst hB hp hT hcor hobl

