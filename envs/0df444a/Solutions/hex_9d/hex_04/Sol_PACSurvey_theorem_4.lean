-- Prove2me | solution 1 for PACSurvey.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:05:20.060438+00:00
-- url     : https://prove2.me/submissions/df59caa7-3947-412e-b95b-a476d371cdbd

import Mathlib
import Definitions.hex_45.hex_56.Def_TCS500_B_Learning
import Definitions.hex_23.hex_f1.Def_ComputationalLearning_Occam
import Theorems.hex_68.hex_8c.Thm_ComputationalLearning_decision_lists_pac_learnable

open MeasureTheory

namespace EHRank

open Atlas500.B

variable {n : ℕ}

/-- Ehrenfeucht–Haussler rank. -/
def rank : BT n → ℕ
  | .leaf _ => 0
  | .node _ l r => if rank l = rank r then rank l + 1 else max (rank l) (rank r)

def leaves : BT n → ℕ
  | .leaf _ => 1
  | .node _ l r => leaves l + leaves r

theorem pow_rank_le_leaves : ∀ T : BT n, 2 ^ rank T ≤ leaves T
  | .leaf _ => by simp [rank, leaves]
  | .node _ l r => by
    have hl := pow_rank_le_leaves l
    have hr := pow_rank_le_leaves r
    simp only [rank, leaves]
    split_ifs with h
    · rw [pow_succ]; rw [← h] at hr; omega
    · rcases le_total (rank l) (rank r) with h' | h'
      · rw [max_eq_right h']; omega
      · rw [max_eq_left h']; omega

theorem nodes_eq_leaves : ∀ T : BT n, T.nodes + 1 = 2 * leaves T
  | .leaf _ => by simp [leaves, BT.nodes]
  | .node _ l r => by
    have := nodes_eq_leaves l; have := nodes_eq_leaves r
    simp only [leaves, BT.nodes]; omega

/-- A tree with at most `s` leaves (`nodes + 1 ≤ 2 s`) has rank at most `log₂ s`. -/
theorem rank_le_log {T : BT n} {s : ℕ} (h : T.nodes + 1 ≤ 2 * s) : rank T ≤ Nat.log 2 s := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have := nodes_eq_leaves T
  exact (pow_rank_le_leaves T).trans (by omega)

/-! List-form decision lists. -/

abbrev Lit (n : ℕ) := Fin n × Bool

def holds (x : Cube n) (a : Lit n) : Bool := x a.1 == a.2

def evalL (x : Cube n) : List (List (Lit n) × Bool) → Bool → Bool
  | [], v => v
  | (c, b) :: t, v => if c.all (holds x) then b else evalL x t v

theorem evalL_append (x : Cube n) (A B : List (List (Lit n) × Bool)) (v : Bool) :
    evalL x (A ++ B) v = evalL x A (evalL x B v) := by
  induction A with
  | nil => rfl
  | cons p t ih => obtain ⟨c, b⟩ := p; simp only [List.cons_append, evalL, ih]

def pre (a : Lit n) (A : List (List (Lit n) × Bool)) : List (List (Lit n) × Bool) :=
  A.map (fun p => (a :: p.1, p.2))

theorem evalL_pre (x : Cube n) (a : Lit n) (A : List (List (Lit n) × Bool)) (v : Bool) :
    evalL x (pre a A) v = if holds x a then evalL x A v else v := by
  induction A with
  | nil => simp [pre, evalL]
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    simp only [pre, List.map_cons, evalL, List.all_cons] at ih ⊢
    rw [ih]; rcases Bool.eq_false_or_eq_true (holds x a) with h | h <;> simp [h]

/-- Blum's conversion of a tree into a decision list (items, default). -/
def toDL : BT n → List (List (Lit n) × Bool) × Bool
  | .leaf b => ([], b)
  | .node i l r =>
    if rank l ≤ rank r then
      (pre (i, false) (toDL l).1 ++ [([(i, false)], (toDL l).2)] ++ (toDL r).1, (toDL r).2)
    else
      (pre (i, true) (toDL r).1 ++ [([(i, true)], (toDL r).2)] ++ (toDL l).1, (toDL l).2)

theorem toDL_correct (x : Cube n) : ∀ T : BT n, evalL x (toDL T).1 (toDL T).2 = T.predict x
  | .leaf b => rfl
  | .node i l r => by
    have hl := toDL_correct x l
    have hr := toDL_correct x r
    simp only [toDL]
    split_ifs
    · simp only [evalL_append, evalL_pre, evalL, List.all_cons, List.all_nil, Bool.and_true]
      simp only [BT.predict, holds]
      by_cases hx : x i = true <;> simp [hx, hl, hr]
    · simp only [evalL_append, evalL_pre, evalL, List.all_cons, List.all_nil, Bool.and_true]
      simp only [BT.predict, holds]
      by_cases hx : x i = true <;> simp [hx, hl, hr]

theorem toDL_len : ∀ T : BT n, ∀ p ∈ (toDL T).1, 1 ≤ p.1.length ∧ p.1.length ≤ rank T
  | .leaf b => by simp [toDL]
  | .node i l r => by
    have hl := toDL_len l
    have hr := toDL_len r
    intro p hp
    simp only [toDL] at hp
    have hrk : rank (BT.node i l r) =
        if rank l = rank r then rank l + 1 else max (rank l) (rank r) := rfl
    split_ifs at hp with h
    · simp only [List.append_assoc, List.mem_append, pre, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨q, hq, rfl⟩ | rfl | hp
      · have := hl q hq; simp only [List.length_cons]; rw [hrk]
        split_ifs with h2 <;> omega
      · simp only [List.length_cons, List.length_nil]; rw [hrk]
        split_ifs with h2 <;> omega
      · have := hr p hp; rw [hrk]; split_ifs with h2 <;> omega
    · simp only [List.append_assoc, List.mem_append, pre, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨q, hq, rfl⟩ | rfl | hp
      · have := hr q hq; simp only [List.length_cons]; rw [hrk]
        split_ifs with h2 <;> omega
      · simp only [List.length_cons, List.length_nil]; rw [hrk]
        split_ifs with h2 <;> omega
      · have := hl p hp; rw [hrk]; split_ifs with h2 <;> omega


open ComputationalLearning in
def pad {k : ℕ} (d0 : Lit n) (c : List (Lit n)) : Condition n k :=
  fun j => c.getD j.val (c.headD d0)

open ComputationalLearning in
theorem eval_pad {k : ℕ} (d0 : Lit n) (c : List (Lit n)) (h1 : 1 ≤ c.length) (hk : c.length ≤ k)
    (x : Cube n) : evalCondition (pad (k := k) d0 c) x = c.all (holds x) := by
  have hmem : ∀ j : Fin k, pad (k := k) d0 c j ∈ c := by
    intro j
    obtain ⟨a, t, rfl⟩ : ∃ a t, c = a :: t := by
      cases c with
      | nil => simp at h1
      | cons a t => exact ⟨a, t, rfl⟩
    simp only [pad, List.headD_cons]
    rw [List.getD_eq_getElem?_getD]
    rcases h : (a :: t)[j.val]? with _ | b
    · simp
    · simpa using List.mem_of_getElem? h
  unfold evalCondition
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro H a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have := H ⟨i, lt_of_lt_of_le hi hk⟩
    simp only [pad, List.getD_eq_getElem _ _ hi] at this
    simp [holds, this]
  · intro H j
    have := H _ (hmem j)
    simpa [holds] using this

open ComputationalLearning in
def conv {k : ℕ} (d0 : Lit n) (A : List (List (Lit n) × Bool)) : List (Condition n k × Bool) :=
  A.map (fun p => (pad d0 p.1, p.2))

open ComputationalLearning in
theorem evalDL_conv {k : ℕ} (d0 : Lit n) (x : Cube n) (v : Bool) :
    ∀ A : List (List (Lit n) × Bool), (∀ p ∈ A, 1 ≤ p.1.length ∧ p.1.length ≤ k) →
      evalDL ((conv (k := k) d0 A, v) : DecisionList n k) x = evalL x A v
  | [], _ => by simp [conv, evalDL, evalL]
  | (c, b) :: t, hA => by
    have ih := evalDL_conv d0 x v t (fun p hp => hA p (List.mem_cons_of_mem _ hp))
    have hc := hA (c, b) List.mem_cons_self
    have he := eval_pad (k := k) d0 c hc.1 hc.2 x
    simp only [evalDL, conv, List.map_cons, List.find?_cons] at ih ⊢
    simp only [evalL]
    rw [he]
    rcases Bool.eq_false_or_eq_true (c.all (holds x)) with h | h
    · simp [h]
    · simp only [h]; simpa [conv] using ih

open ComputationalLearning in
/-- Every tree with at most `s` leaves computes a `(log₂ s)`-decision list. -/
theorem exists_dl {s : ℕ} (hn : 0 < n) (T : BT n) (hT : T.nodes + 1 ≤ 2 * s) :
    ∃ L : DecisionList n (Nat.log 2 s), ∀ x, evalDL L x = T.predict x := by
  refine ⟨(conv (⟨0, hn⟩, true) (toDL T).1, (toDL T).2), fun x => ?_⟩
  rw [evalDL_conv _ x _ _ (fun p hp => ⟨(toDL_len T p hp).1,
    (toDL_len T p hp).2.trans (rank_le_log hT)⟩), toDL_correct]

end EHRank

open ComputationalLearning in
theorem solution {n s : ℕ} (hn : 0 < n)
    (T : Atlas500.B.BT n) (hT : T.nodes + 1 ≤ 2 * s)
    (D : Measure (Cube (Fin n))) [IsProbabilityMeasure D] {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (m : ℕ)
    (hm : 1 / ε * (Real.log (2 * (2 * ((2 * n : ℝ) ^ Nat.log 2 s) + 1) ^ ((2 * n) ^ Nat.log 2 s))
      + Real.log (1 / δ)) ≤ m) :
    (∃ L : DecisionList n (Nat.log 2 s), ∀ x, evalDL L x = T.predict x) ∧
    (∀ S : Fin m → Cube (Fin n) × Bool, IsLabeledBy (fun x => T.predict x) S →
      ∀ (steps : List (Condition n (Nat.log 2 s) × Bool)) (R : Finset (Fin m)),
        IsGreedyPrefix S steps R → R.Nonempty →
          ∃ (c : Condition n (Nat.log 2 s)) (b : Bool), IsUseful S R c b) ∧
    (∀ (S : Fin m → Cube (Fin n) × Bool) (L : DecisionList n (Nat.log 2 s)),
      IsGreedyOutput S L → IsConsistent (evalDL L) S) ∧
    sampleLaw D (fun x => T.predict x) m
      {S | ∃ L : DecisionList n (Nat.log 2 s), IsGreedyOutput S L ∧
        ε < errorOf D (fun x => T.predict x) (evalDL L)} ≤ ENNReal.ofReal δ := by
  obtain ⟨L₀, hL₀⟩ := EHRank.exists_dl hn T hT
  have hcard : (Fintype.card (Condition n (Nat.log 2 s)) : ℝ) = (2 * n : ℝ) ^ Nat.log 2 s := by
    simp [Condition, Fintype.card_prod, mul_comm]
  have hcardN : Fintype.card (Condition n (Nat.log 2 s)) = (2 * n) ^ Nat.log 2 s := by
    simp [Condition, Fintype.card_prod, mul_comm]
  have hm' : 1 / ε * (Real.log (2 * (2 * (Fintype.card (Condition n (Nat.log 2 s)) : ℝ) + 1) ^
      Fintype.card (Condition n (Nat.log 2 s))) + Real.log (1 / δ)) ≤ m := by
    rw [hcard, hcardN]; exact hm
  obtain ⟨h1, h2, h3, -⟩ :=
    ComputationalLearning.decision_lists_pac_learnable hn L₀ D hε hε1 hδ hδ1 m hm'
  have hf : evalDL L₀ = fun x => T.predict x := funext hL₀
  rw [hf] at h1 h3
  exact ⟨⟨L₀, hL₀⟩, h1, h2, h3⟩
