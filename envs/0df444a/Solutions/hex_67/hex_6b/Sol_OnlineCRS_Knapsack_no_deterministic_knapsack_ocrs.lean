-- Prove2me | solution 1 for OnlineCRS.Knapsack.no_deterministic_knapsack_ocrs
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:38.128226+00:00
-- url     : https://prove2.me/submissions/f38a90f0-20e3-44f5-b1e3-4cd1f0b2d838

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Notation.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Definitions.hex_46.hex_b3.Def_OnlineCRS_Knapsack_Model
set_option autoImplicit false
set_option maxHeartbeats 2000000
/- Finite product-measure helpers retained from public accepted submission
728b439d-d65f-49a6-8221-a57189bf41a6 by sometik179, Apache-2.0.
The deterministic knapsack adversary and all target-specific arguments are developed here. -/
-- BEGIN FiniteWeights
noncomputable section
namespace OCRSMatchingProof
open OnlineCRS.Matroid
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

def finsetBoolEquiv : Finset α ≃ (α → Bool) where
  toFun A i := decide (i ∈ A)
  invFun f := Finset.univ.filter (fun i => f i = true)
  left_inv A := by ext i; simp
  right_inv f := by funext i; simp

lemma sum_finset_prod (f : α → Bool → ℝ) :
    (∑ A : Finset α, ∏ i, f i (decide (i ∈ A))) = ∏ i, (f i true + f i false) := by
  calc
    _ = ∑ c : α → Bool, ∏ i, f i (c i) :=
      Fintype.sum_equiv finsetBoolEquiv _ _ (fun _ => rfl)
    _ = ∏ i, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ = _ := by simp only [Fintype.sum_bool]

lemma sum_finset_finset_prod (f : α → Bool → Bool → ℝ) :
    (∑ K : Finset α, ∑ A : Finset α,
      ∏ i, f i (decide (i ∈ K)) (decide (i ∈ A))) =
    ∏ i, (f i true true + f i true false + (f i false true + f i false false)) := by
  simp_rw [sum_finset_prod]
  exact sum_finset_prod (fun i b => f i b true + f i b false)

lemma activeProb_nonneg (p : α → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (A : Finset α) :
    0 ≤ activeProb p A := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

lemma sum_activeProb (p : α → ℝ) : (∑ A : Finset α, activeProb p A) = 1 := by
  have h := sum_finset_prod (fun i b => if b then p i else 1-p i)
  simpa [activeProb] using h

end OCRSMatchingProof
end
-- END FiniteWeights

-- BEGIN FiniteWeightsEvent
noncomputable section
namespace OCRSMatchingProof
open OnlineCRS.Matroid
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

def edgeLocalWeight (q p : α → ℝ) (e : α) (D : Finset α) (i : α) (k a : Bool) : ℝ :=
  (if k then q i else 1-q i) * (if a then p i else 1-p i) *
    if (i = e → k = true) ∧ (i ∈ D → ¬(k = true ∧ a = true)) then 1 else 0

omit [Fintype α] in
lemma edgeLocalWeight_sum (q p : α → ℝ) (e : α) (D : Finset α) (he : e ∉ D) (i : α) :
    edgeLocalWeight q p e D i true true + edgeLocalWeight q p e D i true false +
    (edgeLocalWeight q p e D i false true + edgeLocalWeight q p e D i false false) =
    (if i=e then q e else 1) * (if i∈D then 1-q i*p i else 1) := by
  by_cases hi : i=e
  · subst i
    simp [edgeLocalWeight,he]
    ring
  · by_cases hd : i∈D <;> simp [edgeLocalWeight,hi,hd] <;> ring

lemma successful_event_prod (q p : α → ℝ) (e : α) (D K A : Finset α) :
    activeProb q K * activeProb p A *
      (if e ∈ K ∧ ∀ i ∈ D, ¬(i ∈ K ∧ i ∈ A) then (1 : ℝ) else 0) =
    ∏ i, edgeLocalWeight q p e D i (decide (i∈K)) (decide (i∈A)) := by
  have he : (∀ i : α, (i=e → i∈K) ∧ (i∈D → ¬(i∈K ∧ i∈A))) ↔
      e∈K ∧ ∀ i∈D, ¬(i∈K ∧ i∈A) := by
    constructor
    · intro h
      exact ⟨(h e).1 rfl, fun i hi => (h i).2 hi⟩
    · rintro ⟨hk,hd⟩ i
      exact ⟨fun h => h ▸ hk, fun h => hd i h⟩
  simp only [edgeLocalWeight, decide_eq_true_eq]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Fintype.prod_ite_zero]
  simp only [he]
  split_ifs
  · simp_rw [← mul_ite]
    rw [Finset.prod_mul_distrib]
    rfl
  · rfl

lemma successful_event_mass (q p : α → ℝ) (e : α) (D : Finset α) (he : e ∉ D) :
    (∑ K : Finset α, ∑ A : Finset α,
      activeProb q K * activeProb p A *
        (if e ∈ K ∧ ∀ i ∈ D, ¬(i ∈ K ∧ i ∈ A) then (1 : ℝ) else 0)) =
    q e * ∏ i ∈ D, (1-q i*p i) := by
  simp_rw [successful_event_prod]
  rw [sum_finset_finset_prod]
  simp_rw [edgeLocalWeight_sum q p e D he]
  rw [Finset.prod_mul_distrib]
  simp

end OCRSMatchingProof
end
-- END FiniteWeightsEvent

namespace MaxA3bProb
open OnlineCRS.Matroid
variable {E : Type} [Fintype E] [DecidableEq E]
lemma active_one (K : Finset E) :
    activeProb (fun _ : E => (1 : ℝ)) K = if K = Finset.univ then 1 else 0 := by
  classical
  by_cases hK : K = Finset.univ
  · simp [hK, activeProb]
  · rw [if_neg hK]
    have hnot : ¬ ∀ e : E, e ∈ K := fun h => hK (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨e, he⟩ := not_forall.mp hnot
    unfold activeProb
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])

lemma avoidance_mass (x : E → ℝ) (e : E) (D : Finset E) (he : e ∉ D) :
    (∑ A : Finset E, activeProb x A *
      (if ∀ f ∈ D, f ∉ A then (1 : ℝ) else 0)) = ∏ f ∈ D, (1 - x f) := by
  classical
  have h := OCRSMatchingProof.successful_event_mass (fun _ : E => (1 : ℝ)) x e D he
  rw [Finset.sum_comm] at h
  have hterm (A K : Finset E) :
      activeProb (fun _ : E => (1 : ℝ)) K * activeProb x A *
        (if e ∈ K ∧ ∀ i ∈ D, ¬(i ∈ K ∧ i ∈ A) then (1 : ℝ) else 0) =
      if K = Finset.univ then activeProb x A *
        (if ∀ i ∈ D, i ∉ A then (1 : ℝ) else 0) else 0 := by
    by_cases hK : K = Finset.univ
    · subst K
      simp [active_one]
    · simp [active_one, hK]
  simp_rw [hterm] at h
  simpa using h


end MaxA3bProb
namespace MaxA3bKnapsackImpossible
open OnlineCRS.Matroid OnlineCRS.Knapsack
variable {α : Type} [Fintype α] [DecidableEq α]
lemma singleton_of_positive (x : α → ℝ) (Fam : Finset (Finset α)) (h0 : ∅ ∈ Fam)
    (e : α) (c : ℝ) (hc : 0 < c) (hsel : c ≤ selProb x Fam e) : {e} ∈ Fam := by
  classical
  by_contra hno
  have hn (A : Finset α) : ¬ Selectable Fam A e := by
    intro ha
    exact hno (ha ∅ (Finset.empty_subset _) h0)
  have hp : selProb x Fam e = 0 := by
    unfold selProb
    apply Finset.sum_eq_zero
    intro A _
    exact if_neg (hn A)
  rw [hp] at hsel
  exact (not_lt_of_ge hsel) hc
end MaxA3bKnapsackImpossible

open OnlineCRS.Knapsack
open scoped Pointwise

open OnlineCRS.Knapsack

/-- Proposition 2.8, p. 14: for each positive ground-set size there is a knapsack
constraint that defeats every deterministic greedy OCRS above `(1-b)^(n-1)`. -/
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ∃ s : Fin n → ℝ, (∀ e, 0 ≤ s e ∧ s e ≤ 1) ∧
      ∀ (fam : (Fin n → ℝ) → Finset (Finset (Fin n))) (b c : ℝ),
        0 ≤ b → b ≤ 1 → (1 - b) ^ (n - 1) < c →
          ¬ OnlineCRS.Matroid.IsSelectableDet (knapsackFeasible s) (knapsackPolytope s) b c fam := by
  classical
  let e0 : Fin n := ⟨0, hn⟩
  let s : Fin n → ℝ := fun e => if e = e0 then 1 else 1 / (n : ℝ)
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hinv : 0 < (1 : ℝ) / n := div_pos zero_lt_one hnpos
  have hs : ∀ e, 0 ≤ s e ∧ s e ≤ 1 := by
    intro e
    dsimp [s]
    split_ifs
    · norm_num
    · exact ⟨hinv.le, (div_le_one hnpos).mpr hnreal⟩
  refine ⟨s, hs, ?_⟩
  intro fam b c hb0 hb1 hc hdet
  let y : Fin n → ℝ := fun e => if e = e0 then 0 else 1
  let x : Fin n → ℝ := b • y
  have hy : y ∈ knapsackPolytope s := by
    constructor
    · intro e
      dsimp [y]
      split_ifs <;> norm_num
    · calc
        (∑ e : Fin n, s e * y e) ≤ ∑ _e : Fin n, (1 : ℝ) / n := by
          apply Finset.sum_le_sum
          intro e _
          by_cases he : e = e0
          · simp [s, y, he, hinv.le]
          · simp [s, y, he]
        _ = 1 := by simp [nsmul_eq_mul, hnpos.ne']
  have hx : x ∈ b • knapsackPolytope s := Set.mem_smul_set.mpr ⟨y, hy, rfl⟩
  have hbox : ∀ e, 0 ≤ x e ∧ x e ≤ 1 := by
    intro e
    by_cases he : e = e0
    · simp [x, y, he]
    · simpa [x, y, he] using And.intro hb0 hb1
  have hc0 : 0 < c := lt_of_le_of_lt (pow_nonneg (sub_nonneg.mpr hb1) _) hc
  have hgreedy := hdet.1 x
  have hsingle : ∀ e : Fin n, {e} ∈ fam x := fun e =>
    MaxA3bKnapsackImpossible.singleton_of_positive x (fam x) hgreedy.1 e c hc0
      (hdet.2 x hx e)
  have hpair (i : Fin n) (hi : i ≠ e0) : ¬ knapsackFeasible s (insert e0 {i}) := by
    intro hp
    change (∑ j ∈ insert e0 {i}, s j) ≤ 1 at hp
    rw [Finset.sum_insert (by simpa using Ne.symm hi), Finset.sum_singleton] at hp
    simp [s, hi] at hp
    linarith
  let D : Finset (Fin n) := Finset.univ.erase e0
  have heD : e0 ∉ D := by simp [D]
  have hupper : OnlineCRS.Matroid.selProb x (fam x) e0 ≤ (1 - b) ^ (n - 1) := by
    calc
      _ ≤ ∑ A : Finset (Fin n), OnlineCRS.Matroid.activeProb x A *
          (if ∀ i ∈ D, i ∉ A then (1 : ℝ) else 0) := by
        unfold OnlineCRS.Matroid.selProb
        apply Finset.sum_le_sum
        intro A _
        have hnon := OCRSMatchingProof.activeProb_nonneg x hbox A
        by_cases hsel : OnlineCRS.Matroid.Selectable (fam x) A e0
        · have hav : ∀ i ∈ D, i ∉ A := by
            intro i hiD hiA
            have hi : i ≠ e0 := (Finset.mem_erase.mp hiD).1
            have hmem := hsel {i} (Finset.singleton_subset_iff.mpr hiA) (hsingle i)
            exact hpair i hi (hgreedy.2.2 _ hmem)
          rw [if_pos hsel, if_pos hav, mul_one]
        · rw [if_neg hsel]
          split_ifs <;> positivity
      _ = ∏ i ∈ D, (1 - x i) := by
        rw [← MaxA3bProb.avoidance_mass x e0 D heD]
        apply Finset.sum_congr rfl
        intro A _
        by_cases h : ∀ i ∈ D, i ∉ A
        · simp only [if_pos h]
        · simp only [if_neg h]
      _ = ∏ _i ∈ D, (1 - b) := by
        apply Finset.prod_congr rfl
        intro i hiD
        have hi : i ≠ e0 := (Finset.mem_erase.mp hiD).1
        simp [x, y, hi]
      _ = (1 - b) ^ (n - 1) := by simp [D]
  exact (not_lt_of_ge ((hdet.2 x hx e0).trans hupper)) hc



