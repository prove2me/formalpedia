-- Prove2me | solution 1 for CityOLDC.hpn_depir
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:38:16.427097+00:00
-- url     : https://prove2.me/submissions/96b0344c-0ce1-4d14-a8b4-d28cbcda7dc0

import Mathlib
import Definitions.hex_4b.hex_4d.Def_CityOLDC

-- ===== Lemma2 =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section L2

variable {n : ℕ}

/-- Zero set of a bit vector. -/
def zs (x : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => x i = false

/-- `q ν S = ν(Xᵢ = 0 for all i ∈ S)`. -/
def qS (ν : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = false), ν x

lemma swap_sum (ν : (Fin n → Bool) → ℝ) (h : Finset (Fin n) → ℝ) :
    ∑ S, h S * qS ν S = ∑ x, ν x * ∑ S ∈ (zs x).powerset, h S := by
  unfold qS
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  have : (univ.filter fun S : Finset (Fin n) => ∀ i ∈ S, x i = false) = (zs x).powerset := by
    ext S; simp [zs, subset_iff]
  rw [sum_filter, ← sum_filter, this]
  refine sum_congr rfl fun S _ => ?_
  ring

/-- Inclusion–exclusion for `Pr[all ones]`. -/
lemma allTrue_eq (ν : (Fin n → Bool) → ℝ) :
    ∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), ν x =
      ∑ S, (-1 : ℝ) ^ S.card * qS ν S := by
  rw [swap_sum]
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have hp := Finset.sum_powerset_neg_one_pow_card (x := zs x)
  have hp' : ∑ S ∈ (zs x).powerset, (-1 : ℝ) ^ S.card = if zs x = ∅ then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hp
    push_cast at this
    rw [this]
  rw [hp']
  have : (∀ i, x i = true) ↔ zs x = ∅ := by
    simp [zs, Finset.filter_eq_empty_iff]
  by_cases hx : ∀ i, x i = true
  · rw [if_pos hx, if_pos (this.mp hx)]; ring
  · rw [if_neg hx, if_neg (fun h => hx (this.mpr h))]; ring

/-- Tail of an alternating sum over subsets. -/
lemma tail_bound (Z : Finset (Fin n)) (t : ℕ) :
    |∑ S ∈ Z.powerset, (if t < S.card then (-1 : ℝ) ^ S.card else 0)| ≤
      (Z.powersetCard t).card := by
  rw [sum_powerset_apply_card (fun m => if t < m then (-1 : ℝ) ^ m else 0), card_powersetCard]
  generalize Z.card = w
  by_cases hw : w ≤ t
  · rw [sum_eq_zero]
    · simp
    · intro m hm
      rw [mem_range] at hm
      rw [if_neg (by omega), smul_zero]
  push Not at hw
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  -- full alternating sum is 0
  have hfull : ∑ m ∈ range (v + 1 + 1), ((v + 1).choose m : ℝ) * (-1) ^ m = 0 := by
    have := Int.alternating_sum_range_choose_of_ne (n := v + 1) (by omega)
    have := congrArg (fun z : ℤ => (z : ℝ)) this
    push_cast at this
    rw [← this]; refine sum_congr rfl fun m _ => ?_; ring
  have hpart : ∑ m ∈ range (t + 1), ((v + 1).choose m : ℝ) * (-1) ^ m =
      (-1) ^ t * v.choose t := by
    have := Int.alternating_sum_range_choose_eq_choose (n := v) (m := t)
    have := congrArg (fun z : ℤ => (z : ℝ)) this
    push_cast at this
    rw [← this]; refine sum_congr rfl fun m _ => ?_; ring
  have hsplit : ∑ m ∈ range (v + 1 + 1), (v + 1).choose m • (if t < m then (-1 : ℝ) ^ m else 0) =
      ∑ m ∈ range (v + 1 + 1), ((v + 1).choose m : ℝ) * (-1) ^ m -
        ∑ m ∈ range (t + 1), ((v + 1).choose m : ℝ) * (-1) ^ m := by
    have hsub : range (t + 1) ⊆ range (v + 1 + 1) := range_subset_range.mpr (by omega)
    rw [← sum_sdiff hsub (f := fun m => (v + 1).choose m • (if t < m then (-1 : ℝ) ^ m else 0)),
      ← sum_sdiff hsub (f := fun m => ((v + 1).choose m : ℝ) * (-1) ^ m)]
    have hz : ∑ m ∈ range (t + 1), (v + 1).choose m • (if t < m then (-1 : ℝ) ^ m else 0) = 0 :=
      sum_eq_zero fun m hm => by
        rw [mem_range] at hm; rw [if_neg (by omega), smul_zero]
    rw [hz, add_zero, add_sub_cancel_right]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_sdiff, mem_range, mem_range] at hm
    rw [if_pos (by omega), nsmul_eq_mul]
  rw [hsplit, hfull, hpart, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, Nat.abs_cast]
  exact_mod_cast Nat.choose_le_choose t (Nat.le_succ v)

/-- `|∑_{|S|>t} (-1)^|S| q S| ≤ ∑_{|S|=t} q S` for nonnegative weights. -/
lemma tail_le (ν : (Fin n → Bool) → ℝ) (hν : ∀ x, 0 ≤ ν x) (t : ℕ) :
    |∑ S, (if t < S.card then (-1 : ℝ) ^ S.card else 0) * qS ν S| ≤
      ∑ S, (if S.card = t then (1 : ℝ) else 0) * qS ν S := by
  rw [swap_sum, swap_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (hν x)]
  refine mul_le_mul_of_nonneg_left ?_ (hν x)
  refine (tail_bound (zs x) t).trans (le_of_eq ?_)
  rw [powersetCard_eq_filter, card_filter]
  push_cast
  rfl

end L2

end CityOLDC

namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

/-- Product measure with `Pr[Xᵢ = 0] = e i`. -/
noncomputable def prodM {n : ℕ} (e : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, (if x i then 1 - e i else e i)

lemma qS_prodM {n : ℕ} (e : Fin n → ℝ) (S : Finset (Fin n)) :
    qS (prodM e) S = ∏ i ∈ S, e i := by
  classical
  unfold qS prodM
  rw [sum_filter]
  have : ∀ x : Fin n → Bool, (if ∀ i ∈ S, x i = false then ∏ i, (if x i then 1 - e i else e i)
      else 0) = ∏ i, (if i ∈ S ∧ x i = true then 0 else (if x i then 1 - e i else e i)) := by
    intro x
    by_cases hx : ∀ i ∈ S, x i = false
    · rw [if_pos hx]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [hx i hi]; simp
      · simp [hi]
    · rw [if_neg hx]
      push Not at hx
      obtain ⟨i, hi, hxi⟩ := hx
      refine (prod_eq_zero (mem_univ i) ?_).symm
      rw [if_pos ⟨hi, by simpa using hxi⟩]
  rw [sum_congr rfl fun x _ => this x]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if i ∈ S ∧ b = true then 0 else
    (if b then 1 - e i else e i))]
  rw [← prod_mul_prod_compl S]
  have h2 : ∏ i ∈ Sᶜ, ∑ b : Bool, (if i ∈ S ∧ b = true then (0 : ℝ) else
      (if b then 1 - e i else e i)) = 1 := by
    refine prod_eq_one fun i hi => ?_
    rw [mem_compl] at hi
    simp [hi]
  rw [h2, mul_one]
  refine prod_congr rfl fun i hi => ?_
  simp [hi]

theorem lemma2' (n t : ℕ) (ht : 1 ≤ t) (μ : (Fin n → Bool) → ℝ) (hμ : IsDist μ)
    (hind : TWise μ t) (ε : ℝ) (hε : ∀ i, 1 - ε ≤ marg μ i true) :
    |∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), μ x -
        ∏ i, marg μ i true| ≤ 2 * n * ((n : ℝ) ^ 2 * ε) ^ (t - 1) := by
  classical
  set e : Fin n → ℝ := fun i => marg μ i false with he
  have hsplit : ∀ i, marg μ i true + e i = 1 := by
    intro i
    rw [he]; unfold marg
    rw [← hμ.2, ← sum_filter_add_sum_filter_not univ (fun x : Fin n → Bool => x i = true)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext x; simp
  have he0 : ∀ i, 0 ≤ e i := fun i => sum_nonneg fun x _ => hμ.1 x
  have heε : ∀ i, e i ≤ ε := fun i => by linarith [hε i, hsplit i]
  have he1 : ∀ i, e i ≤ 1 := fun i => by
    have : 0 ≤ marg μ i true := sum_nonneg fun x _ => hμ.1 x
    linarith [hsplit i]
  have hν0 : ∀ x, 0 ≤ prodM e x := fun x =>
    prod_nonneg fun i _ => by split_ifs <;> linarith [he0 i, he1 i]
  have hprod : ∏ i, marg μ i true =
      ∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), prodM e x := by
    have : univ.filter (fun x : Fin n → Bool => ∀ i, x i = true) = {fun _ => true} := by
      ext x; simp [funext_iff]
    rw [this, sum_singleton]
    unfold prodM
    refine prod_congr rfl fun i _ => ?_
    simp only [if_true]
    linarith [hsplit i]
  have hq : ∀ S : Finset (Fin n), S.card ≤ t → qS μ S = qS (prodM e) S := by
    intro S hS
    rw [qS_prodM]
    exact hind S hS (fun _ => false)
  -- the difference is a difference of tails
  have hdiff : ∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), μ x -
      ∏ i, marg μ i true =
      ∑ S, (if t < S.card then (-1 : ℝ) ^ S.card else 0) * qS μ S -
        ∑ S, (if t < S.card then (-1 : ℝ) ^ S.card else 0) * qS (prodM e) S := by
    rw [hprod, allTrue_eq, allTrue_eq, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : t < S.card
    · rw [if_pos hS]
    · rw [if_neg hS, hq S (by omega)]; ring
  have hcnt : ∀ ν : (Fin n → Bool) → ℝ, (∀ S : Finset (Fin n), S.card = t → qS ν S ≤ ε ^ t) →
      ∑ S, (if S.card = t then (1 : ℝ) else 0) * qS ν S ≤ (n.choose t : ℝ) * ε ^ t := by
    intro ν hν
    calc ∑ S, (if S.card = t then (1 : ℝ) else 0) * qS ν S
        ≤ ∑ S, (if S.card = t then ε ^ t else 0) := sum_le_sum fun S _ => by
          split_ifs with h
          · rw [one_mul]; exact hν S h
          · simp
      _ = (n.choose t : ℝ) * ε ^ t := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          congr 1
          have : (univ.filter fun S : Finset (Fin n) => S.card = t) = powersetCard t univ := by
            ext S; simp
          rw [this, card_powersetCard, card_univ, Fintype.card_fin]
  have hqt : ∀ ν : (Fin n → Bool) → ℝ, (∀ S : Finset (Fin n), S.card ≤ t →
      qS ν S = ∏ i ∈ S, e i) → ∀ S : Finset (Fin n), S.card = t → qS ν S ≤ ε ^ t := by
    intro ν hν S hS
    rw [hν S hS.le, ← hS]
    calc ∏ i ∈ S, e i ≤ ∏ _i ∈ S, ε := prod_le_prod (fun i _ => he0 i) (fun i _ => heε i)
      _ = ε ^ S.card := prod_const _
  have hc1 := hcnt μ (hqt μ (fun S hS => (hq S hS).trans (qS_prodM e S)))
  have hc2 := hcnt (prodM e) (hqt _ (fun S _ => qS_prodM e S))
  have hT1 := tail_le μ hμ.1 t
  have hT2 := tail_le (prodM e) hν0 t
  have hmain : |∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), μ x -
      ∏ i, marg μ i true| ≤ 2 * ((n.choose t : ℝ) * ε ^ t) := by
    rw [hdiff]
    refine (abs_sub _ _).trans ?_
    linarith
  -- crude bound by 1
  have hA0 : 0 ≤ ∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), μ x :=
    sum_nonneg fun x _ => hμ.1 x
  have hA1 : ∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), μ x ≤ 1 := by
    rw [← hμ.2]; exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => hμ.1 x)
  have hm0 : ∀ i, 0 ≤ marg μ i true := fun i => sum_nonneg fun x _ => hμ.1 x
  have hm1 : ∀ i, marg μ i true ≤ 1 := fun i => by linarith [hsplit i, he0 i]
  have hP0 : 0 ≤ ∏ i, marg μ i true := prod_nonneg fun i _ => hm0 i
  have hP1 : ∏ i, marg μ i true ≤ 1 := prod_le_one (fun i _ => hm0 i) (fun i _ => hm1 i)
  have hone : |∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), μ x -
      ∏ i, marg μ i true| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : (Nat.choose 0 t : ℝ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [this] at hmain
    simpa using hmain
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε0 : 0 ≤ ε := (he0 ⟨0, hn⟩).trans (heε _)
  by_cases hsmall : (n : ℝ) * ε ≤ 1
  · refine hmain.trans ?_
    have hc : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
    have h1 : (n.choose t : ℝ) * ε ^ t ≤ ((n : ℝ) * ε) ^ t := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hc (pow_nonneg hε0 _)
    have h2 : ((n : ℝ) * ε) ^ t ≤ ((n : ℝ) * ε) ^ (t - 1) :=
      pow_le_pow_of_le_one (by positivity) hsmall (by omega)
    have h3 : ((n : ℝ) * ε) ^ (t - 1) ≤ n * ((n : ℝ) ^ 2 * ε) ^ (t - 1) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hε0 _)
      calc (n : ℝ) ^ (t - 1) = 1 * (n : ℝ) ^ (t - 1) := (one_mul _).symm
        _ ≤ n * (n : ℝ) ^ (t - 1) := mul_le_mul_of_nonneg_right hn1 (by positivity)
        _ ≤ n * (n : ℝ) ^ (2 * (t - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_right₀ hn1 (by omega)
    nlinarith
  · push Not at hsmall
    refine hone.trans ?_
    have : 1 ≤ (n : ℝ) ^ 2 * ε := by nlinarith
    have : 1 ≤ ((n : ℝ) ^ 2 * ε) ^ (t - 1) := one_le_pow₀ this
    nlinarith

end CityOLDC

-- ===== Lemma1 =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section L1

variable {k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Split a sum according to the value of coordinate `j`. -/
lemma sum_split_coord (μ : (Fin k → α) → ℝ) (Φ : (Fin k → α) → Prop) [DecidablePred Φ]
    (j : Fin k) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ univ.filter (fun x => Φ x ∧ P (x j)), μ x =
      ∑ a ∈ univ.filter P, ∑ x ∈ univ.filter (fun x => Φ x ∧ x j = a), μ x := by
  rw [← Finset.sum_fiberwise (univ.filter (fun x => Φ x ∧ P (x j))) (fun x => x j) μ]
  rw [← sum_filter_add_sum_filter_not univ P]
  have h0 : ∑ a ∈ univ.filter (fun a => ¬ P a),
      ∑ x ∈ (univ.filter (fun x => Φ x ∧ P (x j))).filter (fun x => x j = a), μ x = 0 := by
    refine sum_eq_zero fun a ha => sum_eq_zero fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hx
    exact absurd (hx.2 ▸ hx.1.2) ha
  rw [h0, add_zero]
  refine sum_congr rfl fun a ha => ?_
  simp only [mem_filter, mem_univ, true_and] at ha
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ ha⟩, h3⟩

/-- Predicate-form `t`-wise independence. -/
lemma predInd (μ : (Fin k → α) → ℝ) (t : ℕ) (hind : TWise μ t) (P : Fin k → α → Prop)
    [∀ i, DecidablePred (P i)] (S : Finset (Fin k)) :
    ∀ (U : Finset (Fin k)), Disjoint S U → S.card + U.card ≤ t → ∀ z : Fin k → α,
      ∑ x ∈ univ.filter (fun x => (∀ i ∈ U, x i = z i) ∧ ∀ i ∈ S, P i (x i)), μ x =
        (∏ i ∈ U, marg μ i (z i)) * ∏ i ∈ S, ∑ a ∈ univ.filter (P i), marg μ i a := by
  induction S using Finset.induction_on with
  | empty =>
    intro U _ hU z
    rw [prod_empty, mul_one, ← hind U (by simpa using hU) z]
    congr 1
    ext x
    simp
  | insert j S hj ih =>
    intro U hdisj hcard z
    have hjU : j ∉ U := fun h => (disjoint_left.mp hdisj) (mem_insert_self j S) h
    have hdisj' : Disjoint S (insert j U) := by
      rw [disjoint_insert_right]
      exact ⟨hj, (disjoint_insert_left.mp hdisj).2⟩
    have hcard' : S.card + (insert j U).card ≤ t := by
      rw [card_insert_of_notMem hjU]; rw [card_insert_of_notMem hj] at hcard; omega
    have hfilt : (univ.filter fun x : Fin k → α => (∀ i ∈ U, x i = z i) ∧
        ∀ i ∈ insert j S, P i (x i)) =
        univ.filter (fun x => ((∀ i ∈ U, x i = z i) ∧ ∀ i ∈ S, P i (x i)) ∧ P j (x j)) := by
      ext x; simp only [mem_filter, mem_univ, true_and, forall_mem_insert]; tauto
    rw [hfilt, sum_split_coord μ _ j (P j)]
    have hinner : ∀ a ∈ univ.filter (P j),
        ∑ x ∈ univ.filter (fun x => ((∀ i ∈ U, x i = z i) ∧ ∀ i ∈ S, P i (x i)) ∧ x j = a), μ x =
          (∏ i ∈ insert j U, marg μ i (Function.update z j a i)) *
            ∏ i ∈ S, ∑ b ∈ univ.filter (P i), marg μ i b := by
      intro a _
      rw [← ih (insert j U) hdisj' hcard' (Function.update z j a)]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, forall_mem_insert, Function.update_self]
      constructor
      · rintro ⟨⟨hU, hS⟩, hja⟩
        refine ⟨⟨hja, fun i hi => ?_⟩, hS⟩
        rw [Function.update_of_ne (show i ≠ j from fun h => hjU (h ▸ hi))]; exact hU i hi
      · rintro ⟨⟨hja, hU⟩, hS⟩
        refine ⟨⟨fun i hi => ?_, hS⟩, hja⟩
        have := hU i hi
        rwa [Function.update_of_ne (show i ≠ j from fun h => hjU (h ▸ hi))] at this
    rw [sum_congr rfl hinner, ← sum_mul, prod_insert hj]
    have : ∀ a, ∏ i ∈ insert j U, marg μ i (Function.update z j a i) =
        marg μ j a * ∏ i ∈ U, marg μ i (z i) := by
      intro a
      rw [prod_insert hjU, Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ j from fun h => hjU (h ▸ hi))]
    simp_rw [this, ← sum_mul]
    ring

end L1

end CityOLDC

namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section L1b

variable {k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Non-star coordinates. -/
def Iz (star : Fin k → α) (z : Fin k → α) : Finset (Fin k) := univ.filter fun i => z i ≠ star i

/-- Star pattern of `x` outside `Iz z` (`true` = star; `true` on `Iz z`). -/
def proj (star : Fin k → α) (z x : Fin k → α) : Fin k → Bool :=
  fun i => if i ∈ Iz star z then true else decide (x i = star i)

/-- Pushforward to star patterns of `μ` restricted to `x = z` on `Iz z`. -/
def pmz (μ : (Fin k → α) → ℝ) (star : Fin k → α) (z : Fin k → α) (b : Fin k → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x => ∀ i ∈ Iz star z, x i = z i),
    if proj star z x = b then μ x else 0

lemma pmz_nonneg (μ : (Fin k → α) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (star z : Fin k → α) (b) :
    0 ≤ pmz μ star z b :=
  sum_nonneg fun x _ => by split_ifs <;> simp [hμ x]

lemma pmz_all (μ : (Fin k → α) → ℝ) (star z : Fin k → α) :
    ∑ b ∈ univ.filter (fun b : Fin k → Bool => ∀ i, b i = true), pmz μ star z b = μ z := by
  have : univ.filter (fun b : Fin k → Bool => ∀ i, b i = true) = {fun _ => true} := by
    ext b; simp [funext_iff]
  rw [this, sum_singleton]
  unfold pmz
  rw [sum_eq_single z]
  · rw [if_pos]
    funext i
    unfold proj
    split_ifs with h
    · rfl
    · simp only [Iz, mem_filter, mem_univ, true_and, not_not] at h
      simp [h]
  · intro x hx hxz
    rw [if_neg]
    intro hp
    apply hxz
    funext i
    rw [mem_filter] at hx
    by_cases hi : i ∈ Iz star z
    · exact hx.2 i hi
    · have := congrFun hp i
      simp only [proj, if_neg hi, decide_eq_true_eq] at this
      simp only [Iz, mem_filter, mem_univ, true_and, not_not] at hi
      rw [this, hi]
  · intro h; exact absurd (mem_filter.mpr ⟨mem_univ z, fun i _ => rfl⟩) h

lemma qS_pmz (μ : (Fin k → α) → ℝ) (star z : Fin k → α) (S : Finset (Fin k)) :
    qS (pmz μ star z) S =
      if Disjoint S (Iz star z) then
        ∑ x ∈ univ.filter (fun x => (∀ i ∈ Iz star z, x i = z i) ∧ ∀ i ∈ S, x i ≠ star i), μ x
      else 0 := by
  unfold qS pmz
  rw [sum_comm]
  simp_rw [sum_ite_eq, mem_filter, mem_univ, true_and]
  rw [← sum_filter, filter_filter]
  split_ifs with hd
  · refine sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, proj]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i hi => ?_⟩
      have := h2 i hi
      have hni : i ∉ Iz star z := disjoint_left.mp hd hi
      simpa [hni] using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i hi => ?_⟩
      have hni : i ∉ Iz star z := disjoint_left.mp hd hi
      simpa [hni] using h2 i hi
  · refine sum_eq_zero fun x hx => ?_
    exfalso
    rw [mem_filter] at hx
    obtain ⟨i, hiS, hiI⟩ := not_disjoint_iff.mp hd
    have := hx.2.2 i hiS
    simp [proj, hiI] at this

end L1b

end CityOLDC

namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section L1c

variable {k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

lemma sum_marg (μ : (Fin k → α) → ℝ) (hμ : IsDist μ) (i : Fin k) :
    ∑ a, marg μ i a = 1 := by
  unfold marg
  rw [Finset.sum_fiberwise univ (fun x : Fin k → α => x i) μ, hμ.2]

lemma sum_ne_star (μ : (Fin k → α) → ℝ) (hμ : IsDist μ) (i : Fin k) (st : α) :
    ∑ a ∈ univ.filter (fun a => a ≠ st), marg μ i a = 1 - marg μ i st := by
  rw [← sum_marg μ hμ i, ← sum_filter_add_sum_filter_not univ (fun a => a ≠ st)]
  have : univ.filter (fun a : α => ¬ a ≠ st) = {st} := by ext a; simp
  rw [this, sum_singleton]; ring

lemma marg_nonneg (μ : (Fin k → α) → ℝ) (hμ : IsDist μ) (i : Fin k) (a : α) :
    0 ≤ marg μ i a := sum_nonneg fun x _ => hμ.1 x

lemma cnt_bound (f : Finset (Fin k) → ℝ) (t : ℕ) (c : ℝ) (hf : ∀ S : Finset (Fin k), S.card = t → f S ≤ c) :
    ∑ S, (if S.card = t then (1 : ℝ) else 0) * f S ≤ (k.choose t : ℝ) * c := by
  calc ∑ S, (if S.card = t then (1 : ℝ) else 0) * f S
      ≤ ∑ S, (if S.card = t then c else 0) := sum_le_sum fun S _ => by
        split_ifs with h
        · rw [one_mul]; exact hf S h
        · simp
    _ = (k.choose t : ℝ) * c := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 1
        have : (univ.filter fun S : Finset (Fin k) => S.card = t) = powersetCard t univ := by
          ext S; simp
        rw [this, card_powersetCard, card_univ, Fintype.card_fin]

/-- Fiber sums of the product of marginals. -/
lemma fiber_prod (μ : (Fin k → α) → ℝ) (star : Fin k → α) (I : Finset (Fin k)) :
    ∑ z ∈ univ.filter (fun z => Iz star z = I), ∏ i ∈ I, marg μ i (z i) =
      ∏ i ∈ I, ∑ a ∈ univ.filter (fun a => a ≠ star i), marg μ i a := by
  classical
  let h : Fin k → α → ℝ := fun i a =>
    if i ∈ I then (if a ≠ star i then marg μ i a else 0) else (if a = star i then 1 else 0)
  have hz : ∀ z : Fin k → α, (if Iz star z = I then ∏ i ∈ I, marg μ i (z i) else 0) =
      ∏ i, h i (z i) := by
    intro z
    by_cases hI : Iz star z = I
    · rw [if_pos hI, ← prod_mul_prod_compl I]
      have h1 : ∏ i ∈ Iᶜ, h i (z i) = 1 := prod_eq_one fun i hi => by
        rw [mem_compl] at hi
        have : z i = star i := by
          by_contra hne
          exact hi (hI ▸ (by simp [Iz, hne] : i ∈ Iz star z))
        simp [h, hi, this]
      rw [h1, mul_one]
      refine prod_congr rfl fun i hi => ?_
      have : z i ≠ star i := by
        have : i ∈ Iz star z := hI ▸ hi
        simpa [Iz] using this
      simp [h, hi, this]
    · rw [if_neg hI]
      symm
      obtain ⟨i, hi⟩ : ∃ i, (i ∈ Iz star z) ≠ (i ∈ I) := by
        by_contra hc
        push Not at hc
        exact hI (Finset.ext fun i => by rw [hc i])
      refine prod_eq_zero (mem_univ i) ?_
      by_cases hiI : i ∈ I
      · have : i ∉ Iz star z := fun h' => hi (by simp [h', hiI])
        have hz' : z i = star i := by simpa [Iz] using this
        simp [h, hiI, hz']
      · have : i ∈ Iz star z := by by_contra h'; exact hi (by simp [h', hiI])
        have hz' : z i ≠ star i := by simpa [Iz] using this
        simp [h, hiI, hz']
  rw [sum_filter, sum_congr rfl fun z _ => hz z]
  rw [← Fintype.prod_sum h, ← prod_mul_prod_compl I]
  have h2 : ∏ i ∈ Iᶜ, ∑ a, h i a = 1 := prod_eq_one fun i hi => by
    rw [mem_compl] at hi
    simp [h, hi]
  rw [h2, mul_one]
  refine prod_congr rfl fun i hi => ?_
  simp only [h, if_pos hi]
  rw [← sum_filter]

end L1c

end CityOLDC

namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section L1d

variable {k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

lemma marg_le_one (μ : (Fin k → α) → ℝ) (hμ : IsDist μ) (i : Fin k) (a : α) :
    marg μ i a ≤ 1 := by
  rw [← hμ.2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hμ.1 x)

lemma e_facts (μ : (Fin k → α) → ℝ) (hμ : IsDist μ) (star : Fin k → α) (ε : ℝ)
    (hε : ∀ i, 1 - ε ≤ marg μ i (star i)) (S : Finset (Fin k)) :
    0 ≤ ∏ i ∈ S, ∑ a ∈ univ.filter (fun a => a ≠ star i), marg μ i a ∧
    ∏ i ∈ S, ∑ a ∈ univ.filter (fun a => a ≠ star i), marg μ i a ≤ ε ^ S.card ∧
    0 ≤ ε ^ S.card := by
  have h0 : ∀ i, 0 ≤ ∑ a ∈ univ.filter (fun a => a ≠ star i), marg μ i a :=
    fun i => sum_nonneg fun a _ => marg_nonneg μ hμ i a
  refine ⟨prod_nonneg fun i _ => h0 i, ?_⟩
  rcases S.eq_empty_or_nonempty with h | ⟨i0, _⟩
  · subst h; simp
  have hε0 : 0 ≤ ε := by linarith [hε i0, marg_le_one μ hμ i0 (star i0)]
  refine ⟨?_, pow_nonneg hε0 _⟩
  calc ∏ i ∈ S, ∑ a ∈ univ.filter (fun a => a ≠ star i), marg μ i a ≤ ∏ _i ∈ S, ε :=
        prod_le_prod (fun i _ => h0 i) (fun i _ => by rw [sum_ne_star μ hμ]; linarith [hε i])
    _ = ε ^ S.card := prod_const _

lemma pw_bound (m : ℕ) (μ ν : (Fin k → α) → ℝ) (hμ : IsDist μ) (hν : IsDist ν)
    (hiμ : TWise μ m) (hiν : TWise ν m) (hm : ∀ i a, marg μ i a = marg ν i a)
    (star : Fin k → α) (ε : ℝ) (hε : ∀ i, 1 - ε ≤ marg μ i (star i))
    (z : Fin k → α) (hz : (Iz star z).card ≤ m) :
    |μ z - ν z| ≤ 2 * ((k.choose (m - (Iz star z).card) : ℝ) *
      ((∏ i ∈ Iz star z, marg μ i (z i)) * ε ^ (m - (Iz star z).card))) := by
  set I := Iz star z with hI
  set t := m - I.card with ht
  have hval : ∀ (ρ : (Fin k → α) → ℝ), TWise ρ m → (∀ i a, marg ρ i a = marg μ i a) →
      ∀ S : Finset (Fin k), S.card ≤ t → qS (pmz ρ star z) S =
        if Disjoint S I then (∏ i ∈ I, marg μ i (z i)) *
          ∏ i ∈ S, ∑ a ∈ univ.filter (fun a => a ≠ star i), marg μ i a else 0 := by
    intro ρ hρ hρm S hS
    rw [qS_pmz]
    split_ifs with hd
    · have := predInd ρ m hρ (fun i a => a ≠ star i) S I hd (by omega) z
      refine (sum_congr (by ext x; simp [hI]) fun _ _ => rfl).trans (this.trans ?_)
      simp_rw [hρm]
    · rfl
  have hdiff : ∀ ρ, TWise ρ m → (∀ i a, marg ρ i a = marg μ i a) →
      ρ z = ∑ S, (if t < S.card then (-1 : ℝ) ^ S.card else 0) * qS (pmz ρ star z) S +
        ∑ S : Finset (Fin k), (if t < S.card then 0 else (-1 : ℝ) ^ S.card *
          (if Disjoint S I then (∏ i ∈ I, marg μ i (z i)) *
            ∏ i ∈ S, ∑ a ∈ univ.filter (fun a => a ≠ star i), marg μ i a else 0)) := by
    intro ρ hρ hρm
    rw [← pmz_all ρ star z, allTrue_eq, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases h1 : t < S.card
    · rw [if_pos h1, if_pos h1]; ring
    · rw [if_neg h1, if_neg h1, hval ρ hρ hρm S (by omega)]; ring
  have hT : ∀ ρ, IsDist ρ → TWise ρ m → (∀ i a, marg ρ i a = marg μ i a) →
      |∑ S, (if t < S.card then (-1 : ℝ) ^ S.card else 0) * qS (pmz ρ star z) S| ≤
        (k.choose t : ℝ) * ((∏ i ∈ I, marg μ i (z i)) * ε ^ t) := by
    intro ρ hρ hρt hρm
    refine (tail_le _ (pmz_nonneg ρ hρ.1 star z) t).trans (cnt_bound _ t _ fun S hS => ?_)
    rw [hval ρ hρt hρm S hS.le]
    obtain ⟨_, h2, h3⟩ := e_facts μ hμ star ε hε S
    have hp : 0 ≤ ∏ i ∈ I, marg μ i (z i) := prod_nonneg fun i _ => marg_nonneg μ hμ i _
    split_ifs
    · rw [← hS]; exact mul_le_mul_of_nonneg_left h2 hp
    · rw [← hS]; exact mul_nonneg hp h3
  have e1 := hT μ hμ hiμ (fun _ _ => rfl)
  have e2 := hT ν hν hiν (fun i a => (hm i a).symm)
  rw [hdiff μ hiμ (fun _ _ => rfl), hdiff ν hiν (fun i a => (hm i a).symm)]
  rw [show ∀ a b c : ℝ, a + c - (b + c) = a - b from fun a b c => by ring]
  refine (abs_sub _ _).trans ?_
  linarith

lemma small_sum (m s : ℕ) (hsm : s ≤ m) (μ ν : (Fin k → α) → ℝ) (hμ : IsDist μ) (hν : IsDist ν)
    (hiμ : TWise μ m) (hiν : TWise ν m) (hm : ∀ i a, marg μ i a = marg ν i a)
    (star : Fin k → α) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ∀ i, 1 - ε ≤ marg μ i (star i)) :
    ∑ z ∈ univ.filter (fun z => (Iz star z).card < s), |μ z - ν z| ≤
      2 * ε ^ m * ∑ I : Finset (Fin k),
        (if I.card < s then (k.choose (m - I.card) : ℝ) else 0) := by
  calc ∑ z ∈ univ.filter (fun z => (Iz star z).card < s), |μ z - ν z|
      ≤ ∑ z ∈ univ.filter (fun z => (Iz star z).card < s),
        2 * ((k.choose (m - (Iz star z).card) : ℝ) *
          ((∏ i ∈ Iz star z, marg μ i (z i)) * ε ^ (m - (Iz star z).card))) :=
        sum_le_sum fun z hz => pw_bound m μ ν hμ hν hiμ hiν hm star ε hε z
          (by rw [mem_filter] at hz; omega)
    _ = ∑ I ∈ univ.filter (fun I : Finset (Fin k) => I.card < s),
          ∑ z ∈ (univ.filter (fun z => (Iz star z).card < s)).filter (fun z => Iz star z = I),
            2 * ((k.choose (m - (Iz star z).card) : ℝ) *
              ((∏ i ∈ Iz star z, marg μ i (z i)) * ε ^ (m - (Iz star z).card))) :=
        (sum_fiberwise_of_maps_to (fun z hz => by simpa using hz) _).symm
    _ = ∑ I ∈ univ.filter (fun I : Finset (Fin k) => I.card < s),
          2 * ((k.choose (m - I.card) : ℝ) * (ε ^ (m - I.card) *
            ∏ i ∈ I, ∑ a ∈ univ.filter (fun a => a ≠ star i), marg μ i a)) := by
        refine sum_congr rfl fun I hI => ?_
        rw [mem_filter] at hI
        have hset : (univ.filter (fun z => (Iz star z).card < s)).filter
            (fun z => Iz star z = I) = univ.filter (fun z => Iz star z = I) := by
          ext z; simp only [mem_filter, mem_univ, true_and]; constructor
          · exact fun h => h.2
          · intro h; exact ⟨h ▸ hI.2, h⟩
        rw [hset, ← fiber_prod μ star I]
        simp only [Finset.mul_sum]
        refine sum_congr rfl fun z hz => ?_
        rw [mem_filter] at hz; rw [hz.2]; ring
    _ ≤ ∑ I ∈ univ.filter (fun I : Finset (Fin k) => I.card < s),
          2 * ((k.choose (m - I.card) : ℝ) * (ε ^ (m - I.card) * ε ^ I.card)) := by
        refine sum_le_sum fun I _ => ?_
        obtain ⟨_, h2, _⟩ := e_facts μ hμ star ε hε I
        have hC : (0 : ℝ) ≤ k.choose (m - I.card) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 (pow_nonneg hε0 _)) hC) (by norm_num)
    _ = 2 * ε ^ m * ∑ I : Finset (Fin k),
          (if I.card < s then (k.choose (m - I.card) : ℝ) else 0) := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun I _ => ?_
        split_ifs with h
        · rw [mul_comm (ε ^ (m - I.card)), ← pow_add, Nat.add_sub_cancel' (by omega : I.card ≤ m)]
          ring
        · simp

lemma tail_mass (m s : ℕ) (hsm : s ≤ m) (μ : (Fin k → α) → ℝ) (hμ : IsDist μ) (hi : TWise μ m)
    (star : Fin k → α) (ε : ℝ) (hε : ∀ i, 1 - ε ≤ marg μ i (star i)) :
    ∑ z ∈ univ.filter (fun z => ¬ (Iz star z).card < s), μ z ≤ (k.choose s : ℝ) * ε ^ s := by
  calc ∑ z ∈ univ.filter (fun z => ¬ (Iz star z).card < s), μ z
      ≤ ∑ z, μ z * ∑ J : Finset (Fin k),
          (if J.card = s ∧ J ⊆ Iz star z then (1 : ℝ) else 0) := by
        rw [sum_filter]
        refine sum_le_sum fun z _ => ?_
        have hJ0 : 0 ≤ ∑ J : Finset (Fin k),
            (if J.card = s ∧ J ⊆ Iz star z then (1 : ℝ) else 0) :=
          sum_nonneg fun J _ => by split_ifs <;> norm_num
        by_cases h : (Iz star z).card < s
        · rw [if_neg (not_not.mpr h)]; exact mul_nonneg (hμ.1 z) hJ0
        · rw [if_pos h]
          obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (show s ≤ (Iz star z).card by omega)
          have h1 : (1 : ℝ) ≤ ∑ J : Finset (Fin k),
              (if J.card = s ∧ J ⊆ Iz star z then (1 : ℝ) else 0) := by
            calc (1 : ℝ) = if J.card = s ∧ J ⊆ Iz star z then (1 : ℝ) else 0 := by
                  rw [if_pos ⟨hJc, hJ⟩]
              _ ≤ _ := single_le_sum
                  (f := fun J => if J.card = s ∧ J ⊆ Iz star z then (1 : ℝ) else 0)
                  (fun J _ => by split_ifs <;> norm_num) (mem_univ J)
          nlinarith [hμ.1 z]
    _ = ∑ J : Finset (Fin k), ∑ z, μ z * (if J.card = s ∧ J ⊆ Iz star z then (1 : ℝ) else 0) := by
        simp only [Finset.mul_sum]; exact sum_comm
    _ = ∑ J : Finset (Fin k), (if J.card = s then (1 : ℝ) else 0) *
          ∑ x ∈ univ.filter (fun x => ∀ i ∈ J, x i ≠ star i), μ x := by
        refine sum_congr rfl fun J _ => ?_
        rw [sum_filter, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have hsub : J ⊆ Iz star x ↔ ∀ i ∈ J, x i ≠ star i := by
          simp [Iz, subset_iff]
        by_cases h1 : J.card = s
        · by_cases h2 : J ⊆ Iz star x
          · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos (hsub.mp h2)]; ring
          · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg (fun h => h2 (hsub.mpr h))]; ring
        · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    _ ≤ (k.choose s : ℝ) * ε ^ s := cnt_bound _ s _ fun J hJ => by
        have := predInd μ m hi (fun i a => a ≠ star i) J ∅ (disjoint_empty_right J)
          (by rw [card_empty, hJ]; omega) star
        rw [(sum_congr (by ext x; simp) fun _ _ => rfl).trans this, prod_empty, one_mul, ← hJ]
        exact (e_facts μ hμ star ε hε J).2.1

end L1d

lemma Y_bound (k s : ℕ) (hs : 1 ≤ s) :
    ∑ I : Finset (Fin k), (if I.card < s then k.choose (2 * s - I.card) else 0) ≤
      k ^ (3 * s) := by
  rw [show (univ : Finset (Finset (Fin k))) = (univ : Finset (Fin k)).powerset from
    powerset_univ.symm]
  rw [sum_powerset_apply_card (fun j => if j < s then k.choose (2 * s - j) else 0),
    card_univ, Fintype.card_fin]
  rcases Nat.lt_or_ge k 2 with hk | hk
  · refine (sum_eq_zero fun j _ => ?_).le.trans (Nat.zero_le _)
    split_ifs with h
    · rw [Nat.choose_eq_zero_of_lt (show k < 2 * s - j by omega), smul_zero]
    · rw [smul_zero]
  · calc ∑ j ∈ range (k + 1), k.choose j • (if j < s then k.choose (2 * s - j) else 0)
        ≤ ∑ j ∈ range (k + 1), (if j < s then k ^ (2 * s) else 0) := sum_le_sum fun j _ => by
          split_ifs with h
          · rw [smul_eq_mul]
            calc k.choose j * k.choose (2 * s - j) ≤ k ^ j * k ^ (2 * s - j) :=
                  Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
              _ = k ^ (2 * s) := by rw [← pow_add]; congr 1; omega
          · simp
      _ ≤ ∑ j ∈ range s, k ^ (2 * s) := by
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (fun j hj => by simp at hj ⊢; omega)
            (fun _ _ _ => Nat.zero_le _)
      _ = s * k ^ (2 * s) := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ k ^ s * k ^ (2 * s) :=
          Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hk s))
      _ = k ^ (3 * s) := by rw [← pow_add]; congr 1; omega

end CityOLDC

namespace CityOLDC

open Finset

theorem lemma1' (k s : ℕ) (hs : 1 ≤ s) {α : Type} [Fintype α] [DecidableEq α]
    (μ ν : (Fin k → α) → ℝ) (hμ : IsDist μ) (hν : IsDist ν)
    (hiμ : TWise μ (2 * s)) (hiν : TWise ν (2 * s))
    (hm : ∀ i a, marg μ i a = marg ν i a) (star : Fin k → α) (ε : ℝ)
    (hε : ∀ i, 1 - ε ≤ marg μ i (star i)) :
    dTV μ ν ≤ ((k : ℝ) * ε) ^ s + (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) ∧
      dTV μ ν ≤ 2 * (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) := by
  have hd1 : dTV μ ν ≤ 1 := by
    unfold dTV
    have : ∑ x, |μ x - ν x| ≤ ∑ x, (μ x + ν x) := sum_le_sum fun x _ => by
      rw [abs_le]; constructor <;> linarith [hμ.1 x, hν.1 x]
    rw [sum_add_distrib, hμ.2, hν.2] at this; linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have h0 : dTV μ ν = 0 := by
      unfold dTV
      have h1 := hμ.2; have h2 := hν.2
      rw [Fintype.sum_unique] at h1 h2
      rw [Fintype.sum_unique, h1, h2]; simp
    rw [h0]
    simp [zero_pow (by omega : s ≠ 0), zero_pow (by omega : 2 * s - 1 ≠ 0)]
  have hε0 : 0 ≤ ε := by
    linarith [hε ⟨0, hk⟩, marg_le_one μ hμ ⟨0, hk⟩ (star ⟨0, hk⟩)]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Y : ℝ := ∑ I : Finset (Fin k),
    (if I.card < s then (k.choose (2 * s - I.card) : ℝ) else 0) with hYdef
  have hY : Y ≤ (k : ℝ) ^ (3 * s) := by
    have h := Y_bound k s hs
    have h' : Y = ((∑ I : Finset (Fin k),
        (if I.card < s then k.choose (2 * s - I.card) else 0) : ℕ) : ℝ) := by
      rw [hYdef]; push_cast; rfl
    rw [h']; exact_mod_cast h
  have hY0 : 0 ≤ Y := sum_nonneg fun I _ => by split_ifs <;> positivity
  have hmain : dTV μ ν ≤ (k.choose s : ℝ) * ε ^ s + ε ^ (2 * s) * Y := by
    unfold dTV
    rw [← sum_filter_add_sum_filter_not univ (fun z => (Iz star z).card < s)]
    have h1 := small_sum (2 * s) s (by omega) μ ν hμ hν hiμ hiν hm star ε hε0 hε
    have tμ := tail_mass (2 * s) s (by omega) μ hμ hiμ star ε hε
    have tν := tail_mass (2 * s) s (by omega) ν hν hiν star ε
      (fun i => by rw [← hm]; exact hε i)
    have h2 : ∑ z ∈ univ.filter (fun z => ¬ (Iz star z).card < s), |μ z - ν z| ≤
        ∑ z ∈ univ.filter (fun z => ¬ (Iz star z).card < s), (μ z + ν z) :=
      sum_le_sum fun x _ => by rw [abs_le]; constructor <;> linarith [hμ.1 x, hν.1 x]
    rw [sum_add_distrib] at h2
    rw [← hYdef] at h1
    linarith
  have hC : (k.choose s : ℝ) * ε ^ s ≤ ((k : ℝ) * ε) ^ s := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow k s)
      (pow_nonneg hε0 _)
  have hB0 : 0 ≤ (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) := by positivity
  have conj1 : dTV μ ν ≤ ((k : ℝ) * ε) ^ s + (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) := by
    by_cases hsmall : (k : ℝ) * ε ≤ 1
    · have e1 : ε ^ (2 * s) = ε ^ (s - 1) * ε ^ (s + 1) := by
        rw [← pow_add]; congr 1; omega
      have e2 : (k : ℝ) ^ (3 * s) = (k : ℝ) ^ (2 * s - 1) * (k : ℝ) ^ (s + 1) := by
        rw [← pow_add]; congr 1; omega
      have hp : ((k : ℝ) * ε) ^ (s + 1) ≤ 1 := pow_le_one₀ (by positivity) hsmall
      have h3 : ε ^ (2 * s) * Y ≤ (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) := by
        calc ε ^ (2 * s) * Y ≤ ε ^ (2 * s) * (k : ℝ) ^ (3 * s) :=
              mul_le_mul_of_nonneg_left hY (by positivity)
          _ = ((k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1)) * ((k : ℝ) * ε) ^ (s + 1) := by
              rw [e1, e2, mul_pow]; ring
          _ ≤ (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) := mul_le_of_le_one_right hB0 hp
      linarith
    · push Not at hsmall
      have : 1 ≤ ((k : ℝ) * ε) ^ s := one_le_pow₀ hsmall.le
      linarith
  refine ⟨conj1, ?_⟩
  by_cases hε1 : ε ≤ 1
  · have : ((k : ℝ) * ε) ^ s ≤ (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ hk1 (by omega))
        (pow_le_pow_of_le_one hε0 hε1 (by omega)) (by positivity) (by positivity)
    linarith
  · push Not at hε1
    have : 1 ≤ (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) (one_le_pow₀ hε1.le)
    linarith

end CityOLDC

-- ===== Prob =====
namespace CityOLDC

open Finset

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) (E : Ω → Prop) :
    prob E = prob (fun w => E (e w)) := by
  classical
  unfold prob
  have h1 : (univ.filter E).card = (univ.filter fun w => E (e w)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)).symm
  have h2 : Fintype.card Ω = Fintype.card Ω' := (Fintype.card_congr e).symm
  convert congrArg₂ (fun a b : ℕ => (a : ℝ) / (b : ℝ)) h1 h2 using 3

lemma prob_congr {Ω : Type*} [Fintype Ω] (E E' : Ω → Prop) (h : ∀ w, E w ↔ E' w) :
    prob E = prob E' := by
  have : E = E' := funext fun w => propext (h w)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by simp)

end CityOLDC

-- ===== ChrStep =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

/-- Uniform average over a finite type. -/
noncomputable def avgR {X : Type} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

lemma prob_avg {X : Type} [Fintype X] (E : X → Prop) [DecidablePred E] :
    prob E = avgR (fun x => if E x then (1 : ℝ) else 0) := by
  unfold prob avgR
  congr 1
  rw [Finset.natCast_card_filter]
  refine sum_congr rfl fun x _ => ?_
  congr

/-! ### Coordinatewise pushforward -/

section Push

variable {k : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def pushC (f : Fin k → α → β) (μ : (Fin k → α) → ℝ) (z : Fin k → β) : ℝ :=
  ∑ x ∈ univ.filter (fun x => (fun l => f l (x l)) = z), μ x

lemma pushC_sum (f : Fin k → α → β) (μ : (Fin k → α) → ℝ) (p : (Fin k → β) → Prop)
    [DecidablePred p] :
    ∑ z ∈ univ.filter p, pushC f μ z =
      ∑ x ∈ univ.filter (fun x => p (fun l => f l (x l))), μ x := by
  unfold pushC
  symm
  rw [← sum_fiberwise_of_maps_to (t := univ.filter p) (g := fun x => fun l => f l (x l))
    (fun x hx => by simpa using hx)]
  refine sum_congr rfl fun z hz => sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨by rw [h]; exact hz, h⟩

lemma pushC_wsum (f : Fin k → α → β) (μ : (Fin k → α) → ℝ) (h : (Fin k → β) → ℝ) :
    ∑ z, pushC f μ z * h z = ∑ x, μ x * h (fun l => f l (x l)) := by
  unfold pushC
  simp_rw [sum_mul]
  rw [← sum_fiberwise univ (fun x => fun l => f l (x l)) (fun x => μ x * h (fun l => f l (x l)))]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x hx => ?_
  rw [mem_filter] at hx
  rw [hx.2]

lemma pushC_nonneg (f : Fin k → α → β) (μ : (Fin k → α) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (z) :
    0 ≤ pushC f μ z := sum_nonneg fun x _ => hμ x

lemma pushC_dist (f : Fin k → α → β) (μ : (Fin k → α) → ℝ) (hμ : IsDist μ) :
    IsDist (pushC f μ) := by
  refine ⟨pushC_nonneg f μ hμ.1, ?_⟩
  have := pushC_wsum f μ (fun _ => 1)
  simp only [mul_one] at this
  rw [this, hμ.2]

lemma push_ind [Nonempty α] (f : Fin k → α → β) (μ : (Fin k → α) → ℝ) (t : ℕ) (hind : TWise μ t)
    (S : Finset (Fin k)) (hS : S.card ≤ t) (y : Fin k → β) :
    ∑ z ∈ univ.filter (fun z => ∀ i ∈ S, z i = y i), pushC f μ z =
      ∏ i ∈ S, ∑ a ∈ univ.filter (fun a => f i a = y i), marg μ i a := by
  rw [pushC_sum]
  have := predInd μ t hind (fun i a => f i a = y i) S ∅ (disjoint_empty_right _)
    (by simpa using hS) (fun _ => Classical.arbitrary α)
  rw [prod_empty, one_mul] at this
  rw [← this]
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

lemma push_marg [Nonempty α] (f : Fin k → α → β) (μ : (Fin k → α) → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hind : TWise μ t) (i : Fin k) (b : β) :
    marg (pushC f μ) i b = ∑ a ∈ univ.filter (fun a => f i a = b), marg μ i a := by
  have := push_ind f μ t hind {i} (by simpa using ht) (fun _ => b)
  rw [prod_singleton] at this
  rw [← this]
  unfold marg
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

lemma push_twise [Nonempty α] (f : Fin k → α → β) (μ : (Fin k → α) → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hind : TWise μ t) : TWise (pushC f μ) t := by
  intro S hS y
  rw [push_ind f μ t hind S hS y]
  exact prod_congr rfl fun i _ => (push_marg f μ t ht hind i (y i)).symm

end Push

/-! ### Product measures -/

section Prod

variable {k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

def prodD (f : Fin k → α → ℝ) (z : Fin k → α) : ℝ := ∏ l, f l (z l)

lemma prodD_filter (f : Fin k → α → ℝ) (hf1 : ∀ i, ∑ a, f i a = 1) (S : Finset (Fin k))
    (y : Fin k → α) :
    ∑ z ∈ univ.filter (fun z => ∀ i ∈ S, z i = y i), prodD f z = ∏ i ∈ S, f i (y i) := by
  classical
  let h : Fin k → α → ℝ := fun l a => if l ∈ S then (if a = y l then f l a else 0) else f l a
  have hz : ∀ z : Fin k → α, (if ∀ i ∈ S, z i = y i then prodD f z else 0) =
      ∏ l, h l (z l) := by
    intro z
    by_cases hz : ∀ i ∈ S, z i = y i
    · rw [if_pos hz]
      refine prod_congr rfl fun l _ => ?_
      by_cases hl : l ∈ S
      · simp [h, hl, hz l hl]
      · simp [h, hl]
    · rw [if_neg hz]
      push Not at hz
      obtain ⟨i, hi, hne⟩ := hz
      exact (prod_eq_zero (mem_univ i) (by simp [h, hi, hne])).symm
  rw [sum_filter, sum_congr rfl fun z _ => hz z, ← Fintype.prod_sum h]
  rw [← prod_mul_prod_compl S]
  have h2 : ∏ i ∈ Sᶜ, ∑ a, h i a = 1 := prod_eq_one fun i hi => by
    rw [mem_compl] at hi
    simp only [h, if_neg hi]; exact hf1 i
  rw [h2, mul_one]
  refine prod_congr rfl fun i hi => ?_
  simp [h, hi]

lemma prodD_marg (f : Fin k → α → ℝ) (hf1 : ∀ i, ∑ a, f i a = 1) (i : Fin k) (a : α) :
    marg (prodD f) i a = f i a := by
  have := prodD_filter f hf1 {i} (fun _ => a)
  rw [prod_singleton] at this
  rw [← this]; unfold marg
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

lemma prodD_twise (f : Fin k → α → ℝ) (hf1 : ∀ i, ∑ a, f i a = 1) (t : ℕ) :
    TWise (prodD f) t := by
  intro S _ y
  rw [prodD_filter f hf1 S y]
  exact prod_congr rfl fun i _ => (prodD_marg f hf1 i (y i)).symm

lemma prodD_dist [Nonempty α] (f : Fin k → α → ℝ) (hf0 : ∀ i a, 0 ≤ f i a) (hf1 : ∀ i, ∑ a, f i a = 1) :
    IsDist (prodD f) := by
  refine ⟨fun z => prod_nonneg fun l _ => hf0 l (z l), ?_⟩
  have := prodD_filter f hf1 ∅ (fun _ => Classical.arbitrary α)
  rw [prod_empty] at this
  rw [← this]
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end Prod

/-- A `[0,1]`-valued test distinguishes two distributions by at most their TV distance. -/
lemma test_le_dTV {k : ℕ} {α : Type} [Fintype α] [DecidableEq α] (μ ν : (Fin k → α) → ℝ)
    (hμ : IsDist μ) (hν : IsDist ν) (h : (Fin k → α) → ℝ) (h0 : ∀ z, 0 ≤ h z)
    (h1 : ∀ z, h z ≤ 1) :
    |∑ z, (μ z - ν z) * h z| ≤ dTV μ ν := by
  have e : ∑ z, (μ z - ν z) * h z = ∑ z, (μ z - ν z) * (h z - 1 / 2) := by
    have : ∑ z, (μ z - ν z) * (1 / 2) = 0 := by
      rw [← sum_mul, sum_sub_distrib, hμ.2, hν.2]; ring
    rw [← sub_zero (∑ z, (μ z - ν z) * h z), ← this, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => by ring
  rw [e]
  unfold dTV
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [abs_mul]
  have : |h z - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [h0 z, h1 z]
  nlinarith [abs_nonneg (μ z - ν z)]

end CityOLDC

namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section ChrOne

variable (L : LDC)

def colZ1 (P : Finset L.Pos) (q : L.Pos) : Option L.Pos := if q ∈ P then some q else none

noncomputable def xiQ (x : L.Idx) (q : Fin L.k → L.Pos) : ℝ :=
  avgR (fun c : L.ρ => if (fun l => L.query x c l) = q then (1 : ℝ) else 0)

lemma xi_wsum (x : L.Idx) (h : (Fin L.k → L.Pos) → ℝ) :
    ∑ q, xiQ L x q * h q = avgR (fun c : L.ρ => h (fun l => L.query x c l)) := by
  unfold xiQ avgR
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  simp [ite_mul]

lemma xi_filter (x : L.Idx) (p : (Fin L.k → L.Pos) → Prop) [DecidablePred p] :
    ∑ q ∈ univ.filter p, xiQ L x q =
      avgR (fun c : L.ρ => if p (fun l => L.query x c l) then (1 : ℝ) else 0) := by
  rw [sum_filter]
  have := xi_wsum L x (fun q => if p q then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  exact this

lemma xi_marg (t : ℕ) (hsm : L.Smooth t) (ht : 1 ≤ t) (x : L.Idx) (l : Fin L.k) (a : L.Pos) :
    marg (xiQ L x) l a = (Fintype.card L.Pos : ℝ)⁻¹ := by
  have h := hsm x {l} (by simp; omega) (fun _ => a)
  rw [prob_avg, card_singleton, pow_one] at h
  unfold marg
  rw [xi_filter, ← h]
  congr 1; funext c; simp

lemma xi_twise (t : ℕ) (hsm : L.Smooth t) (ht : 1 ≤ t) (x : L.Idx) : TWise (xiQ L x) t := by
  intro S hS v
  rw [prod_congr rfl (fun l _ => xi_marg L t hsm ht x l (v l)), prod_const, xi_filter]
  have h := hsm x S hS v
  rw [prob_avg] at h
  rw [← h]

lemma xi_dist [Nonempty L.ρ] (x : L.Idx) : IsDist (xiQ L x) := by
  refine ⟨fun q => div_nonneg (sum_nonneg fun c _ => by split_ifs <;> norm_num)
    (Nat.cast_nonneg _), ?_⟩
  have := xi_wsum L x (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  unfold avgR
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- Answer kernel for one coordinate: a repeated position is answered with its known image,
a fresh one with a uniform unused value. -/
noncomputable def Kl (b : Equiv.Perm L.Pos) (P : Finset L.Pos) (y : Option L.Pos) (a : L.Pos) :
    ℝ :=
  match y with
  | some q => if a = b q then 1 else 0
  | none => if a ∉ P.image b then ((univ.filter (fun a' => a' ∉ P.image b)).card : ℝ)⁻¹ else 0

/-- Marginal law of the collision variable of one coordinate. -/
noncomputable def gl (P : Finset L.Pos) (y : Option L.Pos) : ℝ :=
  match y with
  | some q => if q ∈ P then (Fintype.card L.Pos : ℝ)⁻¹ else 0
  | none => ((univ.filter (fun q => q ∉ P)).card : ℝ) / Fintype.card L.Pos

lemma Kl_nonneg (b : Equiv.Perm L.Pos) (P : Finset L.Pos) (y : Option L.Pos) (a : L.Pos) :
    0 ≤ Kl L b P y a := by
  cases y <;> simp only [Kl] <;> split_ifs <;> positivity

lemma Kl_sum_le (b : Equiv.Perm L.Pos) (P : Finset L.Pos) (y : Option L.Pos) :
    ∑ a, Kl L b P y a ≤ 1 := by
  cases y with
  | some q => simp [Kl]
  | none =>
    simp only [Kl]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (univ.filter (fun a' => a' ∉ P.image b)).card with h | h
    · rw [h]; simp
    · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne')]

lemma gl_eq (P : Finset L.Pos) (y : Option L.Pos) :
    ∑ a ∈ univ.filter (fun a => colZ1 L P a = y), (Fintype.card L.Pos : ℝ)⁻¹ = gl L P y := by
  rw [sum_const, nsmul_eq_mul]
  cases y with
  | none =>
    simp only [gl]
    rw [div_eq_mul_inv]
    congr 3
    ext a; by_cases ha : a ∈ P <;> simp [colZ1, ha]
  | some q =>
    simp only [gl]
    by_cases hq : q ∈ P
    · rw [if_pos hq]
      have : univ.filter (fun a => colZ1 L P a = some q) = {q} := by
        ext a; by_cases ha : a ∈ P <;> simp [colZ1, ha]
        · exact fun h => ha (h ▸ hq)
      rw [this, card_singleton]; simp
    · rw [if_neg hq]
      have : univ.filter (fun a => colZ1 L P a = some q) = ∅ := by
        ext a; by_cases ha : a ∈ P <;> simp [colZ1, ha]
        · exact fun h => hq (h ▸ ha)
      rw [this]; simp

lemma card_notin_image (b : Equiv.Perm L.Pos) (P : Finset L.Pos) :
    (univ.filter (fun a' => a' ∉ P.image b)).card = (univ.filter (fun q => q ∉ P)).card := by
  have h1 : univ.filter (fun a' => a' ∉ P.image b) = (P.image b)ᶜ := by ext; simp
  have h2 : univ.filter (fun q => q ∉ P) = Pᶜ := by ext; simp
  rw [h1, h2, card_compl, card_compl, card_image_of_injective _ b.injective]

lemma gl_K [Nonempty L.Pos] (b : Equiv.Perm L.Pos) (P : Finset L.Pos) (a : L.Pos) :
    ∑ y, gl L P y * Kl L b P y a = (Fintype.card L.Pos : ℝ)⁻¹ := by
  have hM : (0 : ℝ) < Fintype.card L.Pos := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_option]
  simp only [gl, Kl]
  rw [Finset.sum_eq_single (b.symm a)]
  · have himg : a ∈ P.image b ↔ b.symm a ∈ P := by
      constructor
      · rintro h; obtain ⟨q, hq, rfl⟩ := mem_image.mp h; simpa using hq
      · intro h; exact mem_image.mpr ⟨_, h, by simp⟩
    simp only [Equiv.apply_symm_apply, if_true, mul_one]
    by_cases ha : b.symm a ∈ P
    · rw [if_neg (not_not.mpr (himg.mpr ha)), if_pos ha]; ring
    · rw [if_pos (fun h => ha (himg.mp h)), if_neg ha, card_notin_image]
      have hc : (0 : ℝ) < (univ.filter (fun q => q ∉ P)).card := by
        exact_mod_cast card_pos.mpr ⟨b.symm a, by simp [ha]⟩
      field_simp
      ring
  · intro q _ hq
    have : a ≠ b q := fun h => hq (by rw [h]; simp)
    simp [this]
  · simp

noncomputable def Kv (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos)
    (z : Fin L.k → Option L.Pos) (a : Fin L.k → L.Pos) : ℝ :=
  ∏ l, Kl L (β l) (P l) (z l) (a l)

lemma Kv_nonneg (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) (z a) :
    0 ≤ Kv L β P z a := prod_nonneg fun l _ => Kl_nonneg L _ _ _ _

lemma Kv_sum_le (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) (z) :
    ∑ a, Kv L β P z a ≤ 1 := by
  unfold Kv
  rw [← Fintype.prod_sum (fun l b => Kl L (β l) (P l) (z l) b)]
  exact prod_le_one (fun l _ => sum_nonneg fun b _ => Kl_nonneg L _ _ _ _)
    (fun l _ => Kl_sum_le L _ _ _)

theorem step_bound (s : ℕ) (hs : 1 ≤ s) (hsm : L.Smooth (2 * s)) [Nonempty L.ρ] (x : L.Idx)
    (n : ℕ) (P : Fin L.k → Finset L.Pos) (hP : ∀ l, (P l).card ≤ n)
    (β : Fin L.k → Equiv.Perm L.Pos) (g : (Fin L.k → L.Pos) → ℝ) (g0 : ∀ a, 0 ≤ g a)
    (g1 : ∀ a, g a ≤ 1) :
    |avgR (fun c : L.ρ => ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a * g a) -
      ∑ a, ((Fintype.card L.Pos : ℝ)⁻¹) ^ L.k * g a| ≤
      2 * (L.k : ℝ) ^ (2 * s - 1) * ((n : ℝ) / Fintype.card L.Pos) ^ (s - 1) := by
  set h : (Fin L.k → Option L.Pos) → ℝ := fun z => ∑ a, Kv L β P z a * g a with hh
  have h0 : ∀ z, 0 ≤ h z := fun z => sum_nonneg fun a _ => mul_nonneg (Kv_nonneg L _ _ _ _) (g0 a)
  have h1 : ∀ z, h z ≤ 1 := fun z =>
    (sum_le_sum fun a _ => mul_le_of_le_one_right (Kv_nonneg L β P z a) (g1 a)).trans
      (Kv_sum_le L β P z)
  rcases Nat.eq_zero_or_pos L.k with hk | hk
  · haveI : IsEmpty (Fin L.k) := by rw [hk]; infer_instance
    have hK : ∀ z a, Kv L β P z a = 1 := fun z a => by unfold Kv; simp
    simp only [hK, one_mul, hk, pow_zero]
    unfold avgR
    have hc : (Fintype.card L.ρ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [sum_const, nsmul_eq_mul, card_univ,
      mul_div_cancel_left₀ _ hc,
      sub_self, abs_zero, Nat.cast_zero, zero_pow (by omega : 2 * s - 1 ≠ 0)]
    simp
  haveI : Nonempty L.Pos := ⟨L.query x (Classical.arbitrary _) ⟨0, hk⟩⟩
  have hM : (0 : ℝ) < Fintype.card L.Pos := by exact_mod_cast Fintype.card_pos
  set lamZ := pushC (fun l => colZ1 L (P l)) (xiQ L x) with hlamZ
  set lamP := prodD (fun l => gl L (P l)) with hlamP
  have hxi := xi_dist L x
  have hxt := xi_twise L (2 * s) hsm (by omega) x
  have hZd : IsDist lamZ := pushC_dist _ _ hxi
  have hZt : TWise lamZ (2 * s) := push_twise _ _ (2 * s) (by omega) hxt
  have hgl : ∀ l y, marg lamZ l y = gl L (P l) y := by
    intro l y
    rw [hlamZ, push_marg _ _ (2 * s) (by omega) hxt]
    rw [sum_congr rfl fun a _ => xi_marg L (2 * s) hsm (by omega) x l a]
    exact gl_eq L (P l) y
  have hgl1 : ∀ l, ∑ y, gl L (P l) y = 1 := fun l => by
    simp_rw [← hgl l]; exact sum_marg lamZ hZd l
  have hPd : IsDist lamP := prodD_dist _ (fun l y => hgl l y ▸ marg_nonneg lamZ hZd l y) hgl1
  have hPt : TWise lamP (2 * s) := prodD_twise _ hgl1 _
  have hm : ∀ l y, marg lamZ l y = marg lamP l y := fun l y => by
    rw [hgl, hlamP, prodD_marg _ hgl1]
  have hε : ∀ l, 1 - (n : ℝ) / Fintype.card L.Pos ≤ marg lamZ l ((fun _ => none) l) := by
    intro l
    rw [hgl]
    simp only [gl]
    have h2 : univ.filter (fun q => q ∉ P l) = (P l)ᶜ := by ext; simp
    rw [h2, card_compl, Nat.cast_sub (card_le_univ _)]
    rw [sub_div, div_self hM.ne']
    have : ((P l).card : ℝ) ≤ n := by exact_mod_cast hP l
    have : ((P l).card : ℝ) / Fintype.card L.Pos ≤ (n : ℝ) / Fintype.card L.Pos :=
      div_le_div_of_nonneg_right this hM.le
    linarith
  have hL1 := (lemma1' L.k s hs lamZ lamP hZd hPd hZt hPt hm (fun _ => none) _ hε).2
  refine le_trans (le_of_eq ?_) ((test_le_dTV lamZ lamP hZd hPd h h0 h1).trans hL1)
  congr 1
  have eA : avgR (fun c : L.ρ => h (fun l => colZ1 L (P l) (L.query x c l))) =
      ∑ z, lamZ z * h z := by
    rw [hlamZ, pushC_wsum, xi_wsum]
  have eB : ∑ a, ((Fintype.card L.Pos : ℝ)⁻¹) ^ L.k * g a = ∑ z, lamP z * h z := by
    have hU : ∀ a : Fin L.k → L.Pos, ∑ z, lamP z * Kv L β P z a =
        ((Fintype.card L.Pos : ℝ)⁻¹) ^ L.k := by
      intro a
      rw [hlamP]
      unfold prodD Kv
      simp_rw [← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun l y => gl L (P l) y * Kl L (β l) (P l) y (a l))]
      rw [prod_congr rfl fun l _ => gl_K L (β l) (P l) (a l), prod_const, card_univ,
        Fintype.card_fin]
    calc ∑ a, ((Fintype.card L.Pos : ℝ)⁻¹) ^ L.k * g a
        = ∑ a, (∑ z, lamP z * Kv L β P z a) * g a :=
          sum_congr rfl fun a _ => by rw [hU a]
      _ = ∑ z, lamP z * h z := by
          simp only [hh, mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => by ring
  rw [eA, eB, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => by ring

end ChrOne

end CityOLDC

-- ===== Chr =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section RunCap

variable {Q R ρ α : Type}

lemma runc_none {B : ℕ} (ans : Q → ρ → R) (r : Fin B → ρ) (n : ℕ) (hn : B ≤ n) (x : Q)
    (k : Option R → OComp Q (Option R) α) :
    (OComp.query x k).run (capOracle B ans r) n = (k none).run (capOracle B ans r) n := by
  have : ¬ (n < B ∧ n < B) := by omega
  simp only [OComp.run, capOracle]
  rw [dif_neg this]

lemma runc_some {B : ℕ} (ans : Q → ρ → R) (r : Fin B → ρ) (n : ℕ) (hn : n < B) (x : Q)
    (k : Option R → OComp Q (Option R) α) :
    (OComp.query x k).run (capOracle B ans r) n =
      (k (some (ans x (r ⟨n, hn⟩)))).run (capOracle B ans r) (n + 1) := by
  simp only [OComp.run, capOracle]
  rw [dif_pos ⟨hn, hn⟩]

lemma runc_congr {B : ℕ} (ans : Q → ρ → R) (T : OComp Q (Option R) α) :
    ∀ (m : ℕ) (r r' : Fin B → ρ), (∀ j : Fin B, m ≤ j.1 → r j = r' j) →
      T.run (capOracle B ans r) m = T.run (capOracle B ans r') m := by
  induction T with
  | ret a => intros; rfl
  | query x k ih =>
    intro m r r' h
    by_cases hm : m < B
    · rw [runc_some ans r m hm, runc_some ans r' m hm, h ⟨m, hm⟩ le_rfl]
      exact ih _ _ r r' fun j hj => h j (by omega)
    · rw [runc_none ans r m (by omega), runc_none ans r' m (by omega)]
      exact ih _ m r r' h

end RunCap

section Avg

lemma avgR_const {X : Type} [Fintype X] [Nonempty X] (c : ℝ) : avgR (fun _ : X => c) = c := by
  unfold avgR
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const, nsmul_eq_mul, card_univ]
  field_simp

lemma avgR_abs_le {X : Type} [Fintype X] (f : X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, |f x| ≤ C) : |avgR f| ≤ C := by
  unfold avgR
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [hC]
  · have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ x, f x| ≤ ∑ x, |f x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : X, C := sum_le_sum fun x _ => h x
      _ = C * Fintype.card X := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

lemma avgR_sub {X : Type} [Fintype X] (f g : X → ℝ) :
    avgR f - avgR g = avgR (fun x => f x - g x) := by
  unfold avgR; rw [← sub_div, sum_sub_distrib]

lemma sum_avgR {X Y : Type} [Fintype X] (s : Finset Y) (f : Y → X → ℝ) :
    ∑ y ∈ s, avgR (f y) = avgR (fun x => ∑ y ∈ s, f y x) := by
  unfold avgR; rw [← sum_div, sum_comm]

lemma avg_split {ρ : Type} [Fintype ρ] [Nonempty ρ] {B : ℕ} (n : Fin B)
    (F : (Fin B → ρ) → ℝ) :
    avgR F = avgR (fun c : ρ => avgR (fun r => F (Function.update r n c))) := by
  classical
  let e := Equiv.piSplitAt n (fun _ : Fin B => ρ)
  have hS : ∀ G : (Fin B → ρ) → ℝ,
      ∑ r, G r = ∑ c, ∑ r' : {j // j ≠ n} → ρ, G (e.symm (c, r')) := by
    intro G
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ (fun r => by simp)
  have hupd : ∀ c c' (r' : {j // j ≠ n} → ρ),
      Function.update (e.symm (c', r')) n c = e.symm (c, r') := by
    intro c c' r'
    funext j
    by_cases hj : j = n
    · subst hj; simp [e, Equiv.piSplitAt_symm_apply]
    · rw [Function.update_of_ne hj]
      simp [e, Equiv.piSplitAt_symm_apply, hj]
  have hcard : Fintype.card (Fin B → ρ) =
      Fintype.card ρ * Fintype.card ({j // j ≠ n} → ρ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hR : (Fintype.card ρ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card ({j // j ≠ n} → ρ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold avgR
  rw [hcard, hS F]
  have hin : ∀ c, ∑ r, F (Function.update r n c) =
      Fintype.card ρ * ∑ r' : {j // j ≠ n} → ρ, F (e.symm (c, r')) := by
    intro c
    rw [hS (fun r => F (Function.update r n c))]
    simp only [hupd]
    rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [hin]
  push_cast
  rw [← sum_div, ← mul_sum]
  field_simp

end Avg

end CityOLDC

namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section Views

variable (L : LDC) (B : ℕ)

def indB (b : Bool) : ℝ := if b = true then 1 else 0

lemma indB_nonneg (b : Bool) : 0 ≤ indB b := by unfold indB; split_ifs <;> norm_num
lemma indB_le_one (b : Bool) : indB b ≤ 1 := by unfold indB; split_ifs <;> norm_num

abbrev Tr := OComp L.Idx (Option (Fin L.k → L.Pos)) Bool

noncomputable def Rv (T : Tr L) (n : ℕ) (π : Fin L.k → Equiv.Perm L.Pos) : ℝ :=
  avgR (fun r : Fin B → L.ρ =>
    indB ((T.run (capOracle B (fun i c l => π l (L.query i c l)) r) n).1))

noncomputable def Sv (T : Tr L) (n : ℕ) : ℝ :=
  avgR (fun u : Fin B → Fin L.k → L.Pos =>
    indB ((T.run (capOracle B (fun (_ : L.Idx) (v : Fin L.k → L.Pos) => v) u) n).1))

lemma avgR_ind_nonneg {X : Type} [Fintype X] (f : X → Bool) : 0 ≤ avgR (fun x => indB (f x)) :=
  div_nonneg (sum_nonneg fun x _ => indB_nonneg _) (Nat.cast_nonneg _)

lemma avgR_ind_le_one {X : Type} [Fintype X] (f : X → Bool) : avgR (fun x => indB (f x)) ≤ 1 := by
  unfold avgR
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  · have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    rw [div_le_one hc]
    calc ∑ x, indB (f x) ≤ ∑ _x : X, (1 : ℝ) := sum_le_sum fun x _ => indB_le_one _
      _ = Fintype.card X := by simp

lemma Sv_nonneg (T : Tr L) (n : ℕ) : 0 ≤ Sv L B T n := avgR_ind_nonneg _
lemma Sv_le_one (T : Tr L) (n : ℕ) : Sv L B T n ≤ 1 := avgR_ind_le_one _

lemma Rv_ret [Nonempty L.ρ] (b : Bool) (n : ℕ) (π) : Rv L B (.ret b) n π = indB b := by
  unfold Rv; simp only [OComp.run]; exact avgR_const _

lemma Sv_ret [Nonempty (Fin L.k → L.Pos)] (b : Bool) (n : ℕ) : Sv L B (.ret b) n = indB b := by
  unfold Sv; simp only [OComp.run]; exact avgR_const _

lemma Rv_none (x : L.Idx) (k : Option (Fin L.k → L.Pos) → Tr L) (n : ℕ) (hn : B ≤ n) (π) :
    Rv L B (.query x k) n π = Rv L B (k none) n π := by
  unfold Rv; simp only [runc_none _ _ n hn]

lemma Sv_none (x : L.Idx) (k : Option (Fin L.k → L.Pos) → Tr L) (n : ℕ) (hn : B ≤ n) :
    Sv L B (.query x k) n = Sv L B (k none) n := by
  unfold Sv; simp only [runc_none _ _ n hn]

lemma Rv_some [Nonempty L.ρ] (x : L.Idx) (k : Option (Fin L.k → L.Pos) → Tr L) (n : ℕ)
    (hn : n < B) (π : Fin L.k → Equiv.Perm L.Pos) :
    Rv L B (.query x k) n π =
      avgR (fun c : L.ρ => Rv L B (k (some (fun l => π l (L.query x c l)))) (n + 1) π) := by
  unfold Rv
  rw [avg_split ⟨n, hn⟩]
  congr 1; funext c; congr 1; funext r
  rw [runc_some _ _ n hn, Function.update_self]
  congr 2
  exact runc_congr _ _ (n + 1) _ r fun j hj =>
    Function.update_of_ne (fun h => by rw [h] at hj; simp at hj) _ _

lemma Sv_some [Nonempty (Fin L.k → L.Pos)] (x : L.Idx) (k : Option (Fin L.k → L.Pos) → Tr L)
    (n : ℕ) (hn : n < B) :
    Sv L B (.query x k) n = avgR (fun v : Fin L.k → L.Pos => Sv L B (k (some v)) (n + 1)) := by
  unfold Sv
  rw [avg_split ⟨n, hn⟩]
  congr 1; funext c; congr 1; funext r
  rw [runc_some _ _ n hn, Function.update_self]
  congr 2
  exact runc_congr _ _ (n + 1) _ r fun j hj =>
    Function.update_of_ne (fun h => by rw [h] at hj; simp at hj) _ _

end Views

section Fiber

variable (L : LDC)

def Agree (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos)
    (π : Fin L.k → Equiv.Perm L.Pos) : Prop :=
  ∀ l, ∀ p ∈ P l, π l p = β l p

instance (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) :
    DecidablePred (Agree L β P) := fun π => by unfold Agree; infer_instance

def Pn (P : Fin L.k → Finset L.Pos) (Q : Fin L.k → L.Pos) : Fin L.k → Finset L.Pos :=
  fun l => insert (Q l) (P l)

def βn (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) (Q : Fin L.k → L.Pos)
    (a : Fin L.k → L.Pos) : Fin L.k → Equiv.Perm L.Pos :=
  fun l => if Q l ∈ P l then β l else Equiv.swap (β l (Q l)) (a l) * β l

def okP (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) (Q : Fin L.k → L.Pos)
    (l : Fin L.k) (b : L.Pos) : Prop :=
  (Q l ∈ P l ∧ b = β l (Q l)) ∨ (Q l ∉ P l ∧ b ∉ (P l).image (β l))

instance (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) (Q : Fin L.k → L.Pos)
    (l : Fin L.k) : DecidablePred (okP L β P Q l) := fun b => by unfold okP; infer_instance

lemma agree1 (b : Equiv.Perm L.Pos) (P : Finset L.Pos) (q : L.Pos) (π1 : Equiv.Perm L.Pos)
    (a1 : L.Pos) :
    ((∀ p ∈ P, π1 p = b p) ∧ π1 q = a1) ↔
      (((q ∈ P ∧ a1 = b q) ∨ (q ∉ P ∧ a1 ∉ P.image b)) ∧
        ∀ p ∈ insert q P, π1 p = (if q ∈ P then b else Equiv.swap (b q) a1 * b) p) := by
  by_cases hq : q ∈ P
  · simp only [hq, if_true, true_and, not_true_eq_false, false_and, or_false,
      insert_eq_of_mem hq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← h2, h1 q hq], h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [h2 q hq, h1]⟩
  · simp only [hq, if_false, false_and, not_false_eq_true, true_and, false_or,
      forall_mem_insert, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hne : ∀ p ∈ P, b p ≠ b q := fun p hp h => hq (b.injective h ▸ hp)
    constructor
    · rintro ⟨h1, h2⟩
      have ha : a1 ∉ P.image b := by
        intro h
        obtain ⟨p, hp, hpa⟩ := mem_image.mp h
        apply hq
        have : π1 q = π1 p := by rw [h2, h1 p hp, hpa]
        exact π1.injective this ▸ hp
      refine ⟨ha, h2, fun p hp => ?_⟩
      rw [Equiv.swap_apply_of_ne_of_ne (hne p hp) (fun h => ha (mem_image.mpr ⟨p, hp, h⟩)),
        h1 p hp]
    · rintro ⟨ha, h2, h1⟩
      refine ⟨fun p hp => ?_, h2⟩
      rw [h1 p hp, Equiv.swap_apply_of_ne_of_ne (hne p hp)
        (fun h => ha (mem_image.mpr ⟨p, hp, h⟩))]

lemma agree_iff (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos)
    (Q : Fin L.k → L.Pos) (π : Fin L.k → Equiv.Perm L.Pos) (a : Fin L.k → L.Pos) :
    (Agree L β P π ∧ (fun l => π l (Q l)) = a) ↔
      ((∀ l, okP L β P Q l (a l)) ∧ Agree L (βn L β P Q a) (Pn L P Q) π) := by
  unfold Agree okP βn Pn
  rw [funext_iff, ← forall_and, ← forall_and]
  exact forall_congr' fun l => agree1 L (β l) (P l) (Q l) (π l) (a l)

/-- The size of an `Agree` fiber does not depend on the base permutations. -/
lemma card_agree (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) :
    (univ.filter (Agree L β P)).card = (univ.filter (Agree L (fun _ => 1) P)).card := by
  let e : (Fin L.k → Equiv.Perm L.Pos) ≃ (Fin L.k → Equiv.Perm L.Pos) :=
    { toFun := fun π l => (β l)⁻¹ * π l
      invFun := fun π l => β l * π l
      left_inv := fun π => by funext l; simp
      right_inv := fun π => by funext l; simp }
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (e.subtypeEquiv fun π => ?_)
  unfold Agree
  simp only [e, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  refine forall_congr' fun l => forall₂_congr fun p _ => ?_
  rw [Equiv.Perm.inv_eq_iff_eq]

lemma card_agree_pos (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) :
    0 < (univ.filter (Agree L β P)).card :=
  card_pos.mpr ⟨β, mem_filter.mpr ⟨mem_univ _, fun _ _ _ => rfl⟩⟩

lemma fiber_dec (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos)
    (Q : Fin L.k → L.Pos) (G : (Fin L.k → Equiv.Perm L.Pos) → (Fin L.k → L.Pos) → ℝ) :
    ∑ π ∈ univ.filter (Agree L β P), G π (fun l => π l (Q l)) =
      ∑ a, if ∀ l, okP L β P Q l (a l) then
        ∑ π ∈ univ.filter (Agree L (βn L β P Q a) (Pn L P Q)), G π a else 0 := by
  rw [← sum_fiberwise (univ.filter (Agree L β P)) (fun π l => π l (Q l))]
  refine sum_congr rfl fun a _ => ?_
  have hset : (univ.filter (Agree L β P)).filter (fun π => (fun l => π l (Q l)) = a) =
      if ∀ l, okP L β P Q l (a l) then univ.filter (Agree L (βn L β P Q a) (Pn L P Q))
      else ∅ := by
    ext π
    rw [filter_filter, mem_filter]
    have := agree_iff L β P Q π a
    split_ifs with h
    · rw [mem_filter]; simp only [mem_univ, true_and]; tauto
    · simp only [mem_univ, true_and, notMem_empty, iff_false]; tauto
  rw [sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2], hset]
  split_ifs <;> simp

end Fiber

end CityOLDC

namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section Main

variable (L : LDC) (B : ℕ)

lemma Kv_ok (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) (Q : Fin L.k → L.Pos)
    (a : Fin L.k → L.Pos) :
    Kv L β P (fun l => colZ1 L (P l) (Q l)) a =
      (if ∀ l, okP L β P Q l (a l) then (1 : ℝ) else 0) /
        ∑ a' : Fin L.k → L.Pos, (if ∀ l, okP L β P Q l (a' l) then (1 : ℝ) else 0) := by
  have hl : ∀ l b, Kl L (β l) (P l) (colZ1 L (P l) (Q l)) b =
      (if okP L β P Q l b then (1 : ℝ) else 0) /
        ∑ b', (if okP L β P Q l b' then (1 : ℝ) else 0) := by
    intro l b
    unfold colZ1 okP
    by_cases hq : Q l ∈ P l
    · simp only [hq, if_true, Kl, true_and, not_true_eq_false, false_and, or_false]
      simp
    · simp only [hq, if_false, Kl, false_and, false_or, true_and, not_false_eq_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      split_ifs <;> simp
  unfold Kv
  simp_rw [hl]
  rw [prod_div_distrib, prod_boole]
  congr 1
  · simp
  · rw [Fintype.prod_sum (fun l b => if okP L β P Q l b then (1 : ℝ) else 0)]
    refine sum_congr rfl fun a' _ => ?_
    rw [prod_boole]; simp

noncomputable def FR (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) (T : Tr L)
    (n : ℕ) : ℝ :=
  (∑ π ∈ univ.filter (Agree L β P), Rv L B T n π) / (univ.filter (Agree L β P)).card

lemma FR_const (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos) (T : Tr L) (n : ℕ)
    (c : ℝ) (h : ∀ π, Rv L B T n π = c) : FR L B β P T n = c := by
  unfold FR
  have hN : ((univ.filter (Agree L β P)).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_agree_pos L β P).ne'
  rw [sum_congr rfl fun π _ => h π, sum_const, nsmul_eq_mul]
  field_simp

lemma FR_query [Nonempty L.ρ] (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos)
    (x : L.Idx) (k : Option (Fin L.k → L.Pos) → Tr L) (n : ℕ) (hn : n < B) :
    FR L B β P (.query x k) n = avgR (fun c : L.ρ =>
      ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a *
        FR L B (βn L β P (fun l => L.query x c l) a) (Pn L P (fun l => L.query x c l))
          (k (some a)) (n + 1)) := by
  have hL : FR L B β P (.query x k) n = avgR (fun c : L.ρ =>
      (∑ π ∈ univ.filter (Agree L β P),
        Rv L B (k (some (fun l => π l (L.query x c l)))) (n + 1) π) /
        (univ.filter (Agree L β P)).card) := by
    unfold FR
    simp_rw [Rv_some L B x k n hn]
    rw [sum_avgR]
    unfold avgR
    beta_reduce
    rw [div_div, ← sum_div]
    ring
  rw [hL]
  congr 1; funext c
  set Q : Fin L.k → L.Pos := fun l => L.query x c l with hQ
  set N' : ℝ := ((univ.filter (Agree L (fun _ => 1) (Pn L P Q))).card : ℝ) with hN'
  have hN'0 : N' ≠ 0 := by
    rw [hN']; exact_mod_cast (card_agree_pos L _ _).ne'
  have hNa : ∀ a, ((univ.filter (Agree L (βn L β P Q a) (Pn L P Q))).card : ℝ) = N' := by
    intro a; rw [hN', card_agree]
  have hN : ((univ.filter (Agree L β P)).card : ℝ) =
      (∑ a : Fin L.k → L.Pos, if ∀ l, okP L β P Q l (a l) then (1 : ℝ) else 0) * N' := by
    have := fiber_dec L β P Q (fun _ _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [this, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [hNa]
  have hnum := fiber_dec L β P Q (fun π a => Rv L B (k (some a)) (n + 1) π)
  rw [hnum, hN, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [Kv_ok]
  unfold FR
  rw [hNa]
  split_ifs with h
  · field_simp
    rfl
  · simp

lemma avgR_fun_pos (g : (Fin L.k → L.Pos) → ℝ) :
    avgR g = ∑ a, ((Fintype.card L.Pos : ℝ)⁻¹) ^ L.k * g a := by
  unfold avgR
  rw [Fintype.card_fun, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun a _ => ?_
  push_cast
  rw [inv_pow, div_eq_inv_mul]

noncomputable def δc (s n : ℕ) : ℝ :=
  2 * (L.k : ℝ) ^ (2 * s - 1) * ((n : ℝ) / Fintype.card L.Pos) ^ (s - 1)

lemma δc_nonneg (s n : ℕ) : 0 ≤ δc L s n := by unfold δc; positivity

theorem main_ind (s : ℕ) (hs : 1 ≤ s) (hsm : L.Smooth (2 * s)) [Nonempty L.ρ]
    [Nonempty (Fin L.k → L.Pos)] (T : Tr L) :
    ∀ (n : ℕ) (β : Fin L.k → Equiv.Perm L.Pos) (P : Fin L.k → Finset L.Pos),
      (∀ l, (P l).card ≤ n) →
      |FR L B β P T n - Sv L B T n| ≤ ∑ m ∈ Ico n B, δc L s m := by
  induction T with
  | ret b =>
    intro n β P _
    rw [FR_const L B β P _ n (indB b) (fun π => Rv_ret L B b n π), Sv_ret, sub_self, abs_zero]
    exact sum_nonneg fun m _ => δc_nonneg L s m
  | query x k ih =>
    intro n β P hP
    by_cases hn : n < B
    · rw [FR_query L B β P x k n hn, Sv_some L B x k n hn]
      rw [avgR_fun_pos L]
      set g : (Fin L.k → L.Pos) → ℝ := fun a => Sv L B (k (some a)) (n + 1) with hg
      have e1 : avgR (fun c : L.ρ =>
          ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a *
            FR L B (βn L β P (fun l => L.query x c l) a) (Pn L P (fun l => L.query x c l))
              (k (some a)) (n + 1)) - ∑ a, ((Fintype.card L.Pos : ℝ)⁻¹) ^ L.k * g a =
          avgR (fun c : L.ρ =>
            ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a *
              (FR L B (βn L β P (fun l => L.query x c l) a) (Pn L P (fun l => L.query x c l))
                (k (some a)) (n + 1) - g a)) +
          (avgR (fun c : L.ρ => ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a * g a)
            - ∑ a, ((Fintype.card L.Pos : ℝ)⁻¹) ^ L.k * g a) := by
        have hadd : ∀ F2 F3 : L.ρ → ℝ, avgR (fun c => F2 c + F3 c) = avgR F2 + avgR F3 := by
          intro F2 F3; unfold avgR; rw [← add_div, ← sum_add_distrib]
        rw [← add_sub_assoc, ← hadd]
        rw [show (fun c : L.ρ => ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a *
            FR L B (βn L β P (fun l => L.query x c l) a) (Pn L P (fun l => L.query x c l))
              (k (some a)) (n + 1)) = (fun c : L.ρ =>
            ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a *
              (FR L B (βn L β P (fun l => L.query x c l) a) (Pn L P (fun l => L.query x c l))
                (k (some a)) (n + 1) - g a) +
            ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a * g a) from by
          funext c; rw [← sum_add_distrib]; refine sum_congr rfl fun a _ => by ring]
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [sum_eq_sum_Ico_succ_bot hn, add_comm (δc L s n)]
      refine add_le_add ?_ (by
        unfold δc
        exact step_bound L s hs hsm x n P hP β g
          (fun a => Sv_nonneg L B _ _) (fun a => Sv_le_one L B _ _))
      refine avgR_abs_le _ _ (sum_nonneg fun m _ => δc_nonneg L s m) fun c => ?_
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a *
            (FR L B (βn L β P (fun l => L.query x c l) a) (Pn L P (fun l => L.query x c l))
              (k (some a)) (n + 1) - g a)|
          ≤ ∑ a, Kv L β P (fun l => colZ1 L (P l) (L.query x c l)) a *
              ∑ m ∈ Ico (n + 1) B, δc L s m := sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg (Kv_nonneg L _ _ _ _)]
            refine mul_le_mul_of_nonneg_left (ih (some a) (n + 1) _ _ fun l => ?_)
              (Kv_nonneg L _ _ _ _)
            unfold Pn
            exact (card_insert_le _ _).trans (by have := hP l; omega)
        _ ≤ ∑ m ∈ Ico (n + 1) B, δc L s m := by
            rw [← sum_mul]
            exact mul_le_of_le_one_left (sum_nonneg fun m _ => δc_nonneg L s m)
              (Kv_sum_le L _ _ _)
    · push Not at hn
      have h1 : FR L B β P (.query x k) n = FR L B β P (k none) n := by
        unfold FR; simp_rw [Rv_none L B x k n hn]
      rw [h1, Sv_none L B x k n hn]
      exact ih none n β P hP

end Main

end CityOLDC

namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

lemma avgR_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avgR f = avgR (fun x => avgR (fun y => f (x, y))) := by
  unfold avgR
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, div_div]
  push_cast; ring_nf

lemma prob_fst {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (E : X → Prop)
    [DecidablePred E] : prob (fun w : X × Y => E w.1) = prob E := by
  rw [prob_avg, prob_avg, avgR_prod]
  congr 1; funext x; exact avgR_const (X := Y) (if E x then (1 : ℝ) else 0)

lemma prob_empty {Ω : Type} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  unfold prob; rw [Fintype.card_eq_zero]; simp

lemma run_cap0 {Q R ρ α : Type} (ans : Q → ρ → R) (r : Fin 0 → ρ) (T : OComp Q (Option R) α)
    (n : ℕ) : T.run (capOracle 0 ans r) n = T.run (fun m (_ : Q) => ((none : Option R), m)) n := by
  induction T generalizing n with
  | ret a => rfl
  | query x k ih =>
    rw [runc_none ans r n (Nat.zero_le _)]
    exact ih none n

theorem chr_bounded' (L : LDC) [Nonempty L.Idx] (s : ℕ) (hs : 1 ≤ s) (hsm : L.Smooth (2 * s))
    (B : ℕ) (A : OAdv L.Idx (Option (Fin L.k → L.Pos)) Bool) :
    advCHR L B A ≤
      B * (2 * (L.k : ℝ) ^ (2 * s - 1) * ((B : ℝ) / Fintype.card L.Pos) ^ (s - 1)) := by
  have hR0 : 0 ≤ (B : ℝ) * (2 * (L.k : ℝ) ^ (2 * s - 1) *
      ((B : ℝ) / Fintype.card L.Pos) ^ (s - 1)) := by positivity
  obtain ⟨i⟩ := ‹Nonempty L.Idx›
  by_cases hρ : Nonempty L.ρ
  · haveI := hρ
    haveI : Nonempty (Fin L.k → L.Pos) := ⟨L.query i (Classical.arbitrary _)⟩
    have hreal : prob (fun w : A.Ω × (Fin L.k → Equiv.Perm L.Pos) × (Fin B → L.ρ) =>
        chrReal L B A w = true) =
        avgR (fun ω => FR L B (fun _ => 1) (fun _ => ∅) (A.comp ω) 0) := by
      rw [prob_avg, avgR_prod]
      congr 1; funext ω
      rw [avgR_prod]
      unfold FR
      have hf : univ.filter (Agree L (fun _ => 1) (fun _ => ∅)) = univ := by
        ext π; simp [Agree]
      rw [hf, card_univ]
      rfl
    have hsim : prob (fun w : A.Ω × (Fin B → Fin L.k → L.Pos) => chrSim L B A w = true) =
        avgR (fun ω => Sv L B (A.comp ω) 0) := by
      rw [prob_avg, avgR_prod]; rfl
    unfold advCHR
    rw [hreal, hsim, avgR_sub]
    refine (avgR_abs_le _ _ (sum_nonneg fun m _ => δc_nonneg L s m) fun ω =>
      main_ind L B s hs hsm (A.comp ω) 0 _ _ (fun l => by simp)).trans ?_
    calc ∑ m ∈ Ico 0 B, δc L s m ≤ ∑ _m ∈ Ico 0 B, δc L s B := sum_le_sum fun m hm => by
          unfold δc
          have hm' : (m : ℝ) ≤ B := by exact_mod_cast (mem_Ico.mp hm).2.le
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hm' (Nat.cast_nonneg _)) _) (by positivity)
      _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; unfold δc; simp
  · rw [not_nonempty_iff] at hρ
    by_cases hv : Nonempty (Fin L.k → L.Pos)
    · exfalso
      obtain ⟨v⟩ := hv
      have h := hsm i ∅ (by simp) v
      rw [prob_empty, card_empty, pow_zero] at h
      norm_num at h
    · rw [not_nonempty_iff] at hv
      rcases Nat.eq_zero_or_pos B with hB | hB
      · subst hB
        set E : A.Ω → Prop := fun ω =>
          ((A.comp ω).run (fun m (_ : L.Idx) => ((none : Option (Fin L.k → L.Pos)), m)) 0).1 =
            true with hE
        haveI : Nonempty (Fin 0 → L.ρ) := ⟨fun j => j.elim0⟩
        haveI : Nonempty (Fin 0 → Fin L.k → L.Pos) := ⟨fun j => j.elim0⟩
        have h1 : prob (fun w : A.Ω × (Fin L.k → Equiv.Perm L.Pos) × (Fin 0 → L.ρ) =>
            chrReal L 0 A w = true) = prob E := by
          rw [← prob_fst (Y := (Fin L.k → Equiv.Perm L.Pos) × (Fin 0 → L.ρ)) E]
          refine prob_congr _ _ fun w => ?_
          unfold chrReal; rw [run_cap0]
        have h2 : prob (fun w : A.Ω × (Fin 0 → Fin L.k → L.Pos) => chrSim L 0 A w = true) =
            prob E := by
          rw [← prob_fst (Y := Fin 0 → Fin L.k → L.Pos) E]
          refine prob_congr _ _ fun w => ?_
          unfold chrSim; rw [run_cap0]
        unfold advCHR
        rw [h1, h2, sub_self, abs_zero]
        exact hR0
      · haveI : IsEmpty (A.Ω × (Fin L.k → Equiv.Perm L.Pos) × (Fin B → L.ρ)) :=
          ⟨fun w => hρ.false (w.2.2 ⟨0, hB⟩)⟩
        haveI : IsEmpty (A.Ω × (Fin B → Fin L.k → L.Pos)) := ⟨fun w => hv.false (w.2 ⟨0, hB⟩)⟩
        unfold advCHR
        rw [prob_empty, prob_empty, sub_self, abs_zero]
        exact hR0

end CityOLDC

-- ===== HpnSim =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

lemma findSome_ite {β γ : Type} (p : β → Prop) [DecidablePred p] (g : β → γ) (l : List β) :
    l.findSome? (fun j => if p j then some (g j) else none) =
      (l.find? (fun j => decide (p j))).map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : p a
    · simp [List.findSome?, h]
    · simp [List.findSome?, h, ih]

lemma avgR_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avgR f = avgR (fun x => f (e x)) := by
  unfold avgR
  rw [Fintype.card_congr e]
  congr 1
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

lemma avgR_mul_const {X : Type} [Fintype X] (f : X → ℝ) (c : ℝ) :
    avgR (fun x => f x * c) = avgR f * c := by
  unfold avgR; rw [← sum_mul]; ring

section Sim

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] {m k : ℕ}

/-- Flat sample vector from blocks. -/
def smpOf {C : Type} (G : (Fin m → F) → C → (Fin k → Fin m → F)) {q w : ℕ}
    (b : Fin q → (Fin w → Fin m → F) × (Fin w → C)) :
    Fin (q * w) → (Fin m → F) × (Fin k → Fin m → F) :=
  fun α => ((b (finProdFinEquiv.symm α).1).1 (finProdFinEquiv.symm α).2,
    G ((b (finProdFinEquiv.symm α).1).1 (finProdFinEquiv.symm α).2)
      ((b (finProdFinEquiv.symm α).1).2 (finProdFinEquiv.symm α).2))

lemma fpf_eq {q w : ℕ} (ℓ : Fin q) (j : Fin w) (h : ℓ.1 * w + j.1 < q * w) :
    (⟨ℓ.1 * w + j.1, h⟩ : Fin (q * w)) = finProdFinEquiv (ℓ, j) := by
  ext; simp [finProdFinEquiv]; ring

lemma blockFind_smpOf {C : Type} (G : (Fin m → F) → C → (Fin k → Fin m → F)) {q w : ℕ}
    (b : Fin q → (Fin w → Fin m → F) × (Fin w → C)) (ℓ : ℕ) (hℓ : ℓ < q) (z : Fin m → F) :
    blockFind F q w (smpOf F G b) ℓ z =
      ((List.finRange w).find? (fun j => decide ((b ⟨ℓ, hℓ⟩).1 j = z))).map
        (fun j => G z ((b ⟨ℓ, hℓ⟩).2 j)) := by
  unfold blockFind
  have hl : (do let a ← List.finRange w; pure (↑a : ℕ) : List ℕ) =
      (List.finRange w).map Fin.val := by simp [List.map_eq_flatMap]
  rw [hl, List.findSome?_map, ← findSome_ite]
  refine congrArg (fun f => List.findSome? f (List.finRange w)) (funext fun j => ?_)
  have h : ℓ * w + j.1 < q * w := by
    have := j.2
    calc ℓ * w + j.1 < ℓ * w + w := by omega
      _ = (ℓ + 1) * w := by ring
      _ ≤ q * w := Nat.mul_le_mul_right _ hℓ
  simp only [Function.comp_apply]
  rw [dif_pos h]
  have e := fpf_eq (⟨ℓ, hℓ⟩ : Fin q) j h
  simp only [smpOf, e, Equiv.symm_apply_apply]
  split_ifs with h1 <;> simp [h1]

/-- Running against block samples only looks at blocks `≥ ℓ`. -/
lemma runSim_congr {C : Type} (G : (Fin m → F) → C → (Fin k → Fin m → F)) {q w : ℕ}
    (T : OComp (Fin m → F) (Option (Fin k → Fin m → F)) Bool) :
    ∀ (ℓ : ℕ) (b b' : Fin q → (Fin w → Fin m → F) × (Fin w → C)),
      (∀ i : Fin q, ℓ ≤ i.1 → b i = b' i) →
      runSim F q w (smpOf F G b) T ℓ = runSim F q w (smpOf F G b') T ℓ := by
  induction T with
  | ret a => intros; rfl
  | query z cont ih =>
    intro ℓ b b' h
    simp only [runSim]
    by_cases hℓ : ℓ < q
    · rw [if_pos hℓ, if_pos hℓ, blockFind_smpOf F G b ℓ hℓ, blockFind_smpOf F G b' ℓ hℓ,
        h ⟨ℓ, hℓ⟩ le_rfl]
      cases (List.finRange w).find? (fun j => decide ((b' ⟨ℓ, hℓ⟩).1 j = z)) with
      | none => rfl
      | some j => exact ih _ (ℓ + 1) b b' fun i hi => h i (by omega)
    · rw [if_neg hℓ, if_neg hℓ]
      exact ih _ ℓ b b' h

/-- Averaging the found sample of one block. -/
lemma block_avg {C : Type} [Fintype C] [Nonempty C] (w : ℕ) (z : Fin m → F) (Φ : C → ℝ) :
    avgR (fun blk : (Fin w → Fin m → F) × (Fin w → C) =>
      match (List.finRange w).find? (fun j => decide (blk.1 j = z)) with
      | some j => Φ (blk.2 j)
      | none => 0) =
    avgR (fun zs : Fin w → Fin m → F => if ∃ j, zs j = z then (1 : ℝ) else 0) * avgR Φ := by
  rw [avgR_prod, ← avgR_mul_const]
  congr 1; funext zs
  cases hf : (List.finRange w).find? (fun j => decide (zs j = z)) with
  | none =>
    have : ¬ ∃ j, zs j = z := by
      rintro ⟨j, hj⟩
      rw [List.find?_eq_none] at hf
      exact hf j (List.mem_finRange j) (by simpa using hj)
    simp only [if_neg this, zero_mul, hf]
    exact avgR_const (X := Fin w → C) 0
  | some j0 =>
    have hj0 := List.find?_some hf
    have : ∃ j, zs j = z := ⟨j0, by simpa using hj0⟩
    simp only [if_pos this, one_mul, hf]
    rw [avg_split j0]
    congr 1; funext c
    simp only [Function.update_self]
    exact avgR_const _

lemma avg_none (w : ℕ) (z : Fin m → F) :
    avgR (fun zs : Fin w → Fin m → F => if ∃ j, zs j = z then (1 : ℝ) else 0) =
      1 - (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by
  have hM : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := by positivity
  have hcard : (Fintype.card (Fin m → F) : ℝ) = (Fintype.card F : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have h1 : ∀ zs : Fin w → Fin m → F, (if ∃ j, zs j = z then (1 : ℝ) else 0) =
      1 - ∏ j, (if zs j = z then (0 : ℝ) else 1) := by
    intro zs
    by_cases h : ∃ j, zs j = z
    · obtain ⟨j, hj⟩ := h
      rw [if_pos ⟨j, hj⟩, prod_eq_zero (mem_univ j) (by simp [hj])]; ring
    · push Not at h
      rw [if_neg (by push Not; exact h), prod_eq_one (fun j _ => by simp [h j])]; ring
  simp_rw [h1, ← avgR_sub]
  rw [avgR_const]
  congr 1
  unfold avgR
  rw [← Fintype.prod_sum (fun (_ : Fin w) (a : Fin m → F) => if a = z then (0 : ℝ) else 1)]
  rw [prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  have hs : ∑ a : Fin m → F, (if a = z then (0 : ℝ) else 1) =
      (Fintype.card F : ℝ) ^ m - 1 := by
    rw [← hcard]
    have := Finset.sum_ite_eq' (univ : Finset (Fin m → F)) z (fun _ => (1 : ℝ))
    simp only [mem_univ, if_true] at this
    have h2 : ∑ a : Fin m → F, (if a = z then (0 : ℝ) else 1) =
        ∑ a : Fin m → F, (1 : ℝ) - ∑ a : Fin m → F, (if a = z then (1 : ℝ) else 0) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [h2, this, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [hs]
  push_cast
  rw [hcard, ← div_pow]
  congr 1
  field_simp

/-- **Static-to-adaptive simulation.** Answering the `ℓ`-th query `z` with the first sample of
block `ℓ` whose point is `z` (abort if none) is within `q (1 - 1/|F|ᵐ)^w` of answering with
fresh `G z c`. -/
theorem sim_close {C : Type} [Fintype C] [Nonempty C] (G : (Fin m → F) → C → (Fin k → Fin m → F))
    (q w : ℕ) (T : OComp (Fin m → F) (Option (Fin k → Fin m → F)) Bool) :
    ∀ ℓ : ℕ,
      |avgR (fun c : Fin q → C => indB ((T.run (capOracle q G c) ℓ).1)) -
        avgR (fun b : Fin q → (Fin w → Fin m → F) × (Fin w → C) =>
          indB (runSim F q w (smpOf F G b) T ℓ))| ≤
        ∑ _i ∈ Ico ℓ q, (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by
  have hδ : 0 ≤ 1 - 1 / (Fintype.card F : ℝ) ^ m := by
    have : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  induction T with
  | ret a =>
    intro ℓ
    simp only [OComp.run, runSim]
    rw [avgR_const, avgR_const, sub_self, abs_zero]
    exact sum_nonneg fun _ _ => pow_nonneg hδ _
  | query z cont ih =>
    intro ℓ
    by_cases hℓ : ℓ < q
    · have hR : avgR (fun c : Fin q → C => indB (((OComp.query z cont).run (capOracle q G c) ℓ).1)) =
          avgR (fun c' : C => avgR (fun c : Fin q → C =>
            indB (((cont (some (G z c'))).run (capOracle q G c) (ℓ + 1)).1))) := by
        rw [avg_split ⟨ℓ, hℓ⟩]
        congr 1; funext c'; congr 1; funext c
        rw [runc_some _ _ ℓ hℓ, Function.update_self]
        congr 2
        exact runc_congr _ _ (ℓ + 1) _ c fun j hj =>
          Function.update_of_ne (show j ≠ (⟨ℓ, hℓ⟩ : Fin q) from
            fun h => by rw [h] at hj; simp at hj) _ _
      have hS : avgR (fun b : Fin q → (Fin w → Fin m → F) × (Fin w → C) =>
          indB (runSim F q w (smpOf F G b) (.query z cont) ℓ)) =
          avgR (fun zs : Fin w → Fin m → F => if ∃ j, zs j = z then (1 : ℝ) else 0) *
            avgR (fun c' : C => avgR (fun b : Fin q → (Fin w → Fin m → F) × (Fin w → C) =>
              indB (runSim F q w (smpOf F G b) (cont (some (G z c'))) (ℓ + 1)))) := by
        rw [← block_avg F w z]
        rw [avg_split ⟨ℓ, hℓ⟩]
        congr 1; funext blk
        have hb : ∀ r : Fin q → (Fin w → Fin m → F) × (Fin w → C),
            blockFind F q w (smpOf F G (Function.update r ⟨ℓ, hℓ⟩ blk)) ℓ z =
              ((List.finRange w).find? (fun j => decide (blk.1 j = z))).map
                (fun j => G z (blk.2 j)) := fun r => by
          rw [blockFind_smpOf F G _ ℓ hℓ, Function.update_self]
        simp only [runSim, if_pos hℓ, hb]
        cases hf : (List.finRange w).find? (fun j => decide (blk.1 j = z)) with
        | none =>
          simp only [Option.map_none]
          exact avgR_const (X := Fin q → (Fin w → Fin m → F) × (Fin w → C)) (indB false)
        | some j =>
          simp only [Option.map_some]
          congr 1; funext b
          congr 1
          exact runSim_congr F G _ (ℓ + 1) _ b fun i hi =>
            Function.update_of_ne (show i ≠ (⟨ℓ, hℓ⟩ : Fin q) from
              fun h => by rw [h] at hi; simp at hi) _ _
      rw [hR, hS, avg_none F w z]
      set X := avgR (fun c' : C => avgR (fun b : Fin q → (Fin w → Fin m → F) × (Fin w → C) =>
        indB (runSim F q w (smpOf F G b) (cont (some (G z c'))) (ℓ + 1)))) with hX
      have hX0 : 0 ≤ X := div_nonneg (sum_nonneg fun _ _ => avgR_ind_nonneg _) (Nat.cast_nonneg _)
      have hX1 : X ≤ 1 := by
        rw [hX]; unfold avgR
        rcases isEmpty_or_nonempty C with h | h
        · simp
        · have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
          rw [div_le_one hc]
          calc _ ≤ ∑ _x : C, (1 : ℝ) := sum_le_sum fun x _ => avgR_ind_le_one _
            _ = Fintype.card C := by simp
      have e : avgR (fun c' : C => avgR (fun c : Fin q → C =>
            indB (((cont (some (G z c'))).run (capOracle q G c) (ℓ + 1)).1))) -
          (1 - (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w) * X =
          avgR (fun c' : C => avgR (fun c : Fin q → C =>
              indB (((cont (some (G z c'))).run (capOracle q G c) (ℓ + 1)).1)) -
            avgR (fun b : Fin q → (Fin w → Fin m → F) × (Fin w → C) =>
              indB (runSim F q w (smpOf F G b) (cont (some (G z c'))) (ℓ + 1)))) +
          (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w * X := by
        rw [← avgR_sub, hX]; ring
      rw [e, sum_eq_sum_Ico_succ_bot hℓ]
      refine (abs_add_le _ _).trans ?_
      have i1 := avgR_abs_le _ _ (sum_nonneg fun _ _ => pow_nonneg hδ _)
          fun c' => ih (some (G z c')) (ℓ + 1)
      have i2 : |(1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w * X| ≤
          (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hδ _) hX0)]
        exact mul_le_of_le_one_right (pow_nonneg hδ _) hX1
      linarith
    · have h1 : ∀ c : Fin q → C, ((OComp.query z cont).run (capOracle q G c) ℓ) =
          (cont none).run (capOracle q G c) ℓ := fun c => runc_none _ _ ℓ (by omega) _ _
      have h2 : ∀ b : Fin q → (Fin w → Fin m → F) × (Fin w → C),
          runSim F q w (smpOf F G b) (.query z cont) ℓ =
            runSim F q w (smpOf F G b) (cont none) ℓ := fun b => by
        simp only [runSim, if_neg hℓ]
      simp only [h1, h2]
      exact ih none ℓ

end Sim

end CityOLDC

-- ===== Hpn =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

lemma avgR_abs_sub_le {X : Type} [Fintype X] (f g : X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, |f x - g x| ≤ C) : |avgR f - avgR g| ≤ C := by
  rw [avgR_sub]; exact avgR_abs_le _ _ hC h

/-- Flattening blocks of samples. -/
def flatE {X Y : Type} (q w : ℕ) :
    (Fin q → (Fin w → X) × (Fin w → Y)) ≃ (Fin (q * w) → X) × (Fin (q * w) → Y) where
  toFun b := (fun α => (b (finProdFinEquiv.symm α).1).1 (finProdFinEquiv.symm α).2,
    fun α => (b (finProdFinEquiv.symm α).1).2 (finProdFinEquiv.symm α).2)
  invFun p ℓ := (fun j => p.1 (finProdFinEquiv (ℓ, j)), fun j => p.2 (finProdFinEquiv (ℓ, j)))
  left_inv b := by funext ℓ; simp
  right_inv p := by ext α <;> dsimp only <;> rw [Prod.mk.eta, Equiv.apply_symm_apply]

theorem hpn_depir' (F : Type) [Field F] [Fintype F] [DecidableEq F] (m e k r q w : ℕ)
    (pts : Fin k → F) (P : MvPolynomial (Fin m) F) (A : HPNSchemeAdv F m k) :
    advHPNScheme F m e k r q pts P A ≤
      advHPN F m e k r (q * w) pts (hpnRed F q w A) +
        2 * q * (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by
  have hδ : 0 ≤ (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by
    have : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    refine pow_nonneg ?_ _
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hqδ : 0 ≤ (q : ℝ) * (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by positivity
  let sh : Equiv.Perm (Fin m → F) → Equiv.Perm ((Fin m → F) × F) := fun π =>
    { toFun := fun p => (p.1, p.2 - MvPolynomial.eval (π.symm p.1) P)
      invFun := fun p => (p.1, p.2 + MvPolynomial.eval (π.symm p.1) P)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hDB : ∀ π τ, hpnDB F π (τ * sh π) P = fun x => τ (x, 0) := by
    intro π τ; funext x; simp [hpnDB, sh]
  let eR : ((A.Ω × Equiv.Perm ((Fin m → F) × F)) × Equiv.Perm (Fin m → F) × TSet k r ×
      (Fin q → HPNCoins F m e k)) ≃
      (A.Ω × Equiv.Perm (Fin m → F) × Equiv.Perm ((Fin m → F) × F) × TSet k r ×
        (Fin q → HPNCoins F m e k)) :=
    { toFun := fun x => (x.1.1, x.2.1, x.1.2 * sh x.2.1, x.2.2.1, x.2.2.2)
      invFun := fun y => ((y.1, y.2.2.1 * (sh y.2.1)⁻¹), y.2.1, y.2.2.2.1, y.2.2.2.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  have hR : |prob (fun x : A.Ω × Equiv.Perm (Fin m → F) × Equiv.Perm ((Fin m → F) × F) ×
        TSet k r × (Fin q → HPNCoins F m e k) =>
      ((A.run x.1 (hpnDB F x.2.1 x.2.2.1 P)).run
        (capOracle q (hpnSample F pts x.2.1 x.2.2.2.1.1) x.2.2.2.2) 0).1 = true) -
    prob (fun x : (hpnRed F q w A).Ω × Equiv.Perm (Fin m → F) × TSet k r ×
        (Fin (q * w) → Fin m → F) × (Fin (q * w) → HPNCoins F m e k) =>
      (hpnRed F q w A).guess x.1 (fun α => (x.2.2.2.1 α,
        hpnSample F pts x.2.1 x.2.2.1.1 (x.2.2.2.1 α) (x.2.2.2.2 α))) = true)| ≤
      q * (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by
    rw [prob_equiv eR]
    simp only [eR, Equiv.coe_fn_mk, hDB]
    rw [prob_avg, prob_avg, avgR_prod (X := A.Ω × Equiv.Perm ((Fin m → F) × F)),
      avgR_prod (X := (hpnRed F q w A).Ω)]
    refine avgR_abs_sub_le _ _ _ hqδ fun v => ?_
    rw [avgR_prod (X := Equiv.Perm (Fin m → F)), avgR_prod (X := Equiv.Perm (Fin m → F))]
    refine avgR_abs_sub_le _ _ _ hqδ fun π => ?_
    rw [avgR_prod (X := TSet k r), avgR_prod (X := TSet k r)]
    refine avgR_abs_sub_le _ _ _ hqδ fun T => ?_
    have h := sim_close F (hpnSample (e := e) F pts π T.1) q w (A.run v.1 (fun x => v.2 (x, 0))) 0
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero] at h
    rw [avgR_equiv (flatE (X := Fin m → F) (Y := HPNCoins F m e k) q w)]
    convert h using 3 <;> rfl
  have hI : |prob (fun x : A.Ω × Equiv.Perm ((Fin m → F) × F) × (Fin q → Fin k → Fin m → F) =>
      ((A.run x.1 (fun y => x.2.1 (y, 0))).run
        (capOracle q (fun (_ : Fin m → F) (u : Fin k → Fin m → F) => u) x.2.2) 0).1 = true) -
    prob (fun x : (hpnRed F q w A).Ω × (Fin (q * w) → Fin m → F) ×
        (Fin (q * w) → Fin k → Fin m → F) =>
      (hpnRed F q w A).guess x.1 (fun α => (x.2.1 α, x.2.2 α)) = true)| ≤
      q * (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by
    rw [prob_equiv (Equiv.prodAssoc A.Ω (Equiv.Perm ((Fin m → F) × F))
      (Fin q → Fin k → Fin m → F))]
    rw [prob_avg, prob_avg, avgR_prod (X := A.Ω × Equiv.Perm ((Fin m → F) × F)),
      avgR_prod (X := (hpnRed F q w A).Ω)]
    refine avgR_abs_sub_le _ _ _ hqδ fun v => ?_
    have h := sim_close F (C := Fin k → Fin m → F) (fun _ u => u) q w
      (A.run v.1 (fun x => v.2 (x, 0))) 0
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero] at h
    rw [avgR_equiv (flatE (X := Fin m → F) (Y := Fin k → Fin m → F) q w)]
    convert h using 3 <;> rfl
  unfold advHPNScheme advHPN
  have t1 := abs_sub_le
    (prob (fun x : A.Ω × Equiv.Perm (Fin m → F) × Equiv.Perm ((Fin m → F) × F) ×
        TSet k r × (Fin q → HPNCoins F m e k) =>
      ((A.run x.1 (hpnDB F x.2.1 x.2.2.1 P)).run
        (capOracle q (hpnSample F pts x.2.1 x.2.2.2.1.1) x.2.2.2.2) 0).1 = true))
    (prob (fun x : (hpnRed F q w A).Ω × Equiv.Perm (Fin m → F) × TSet k r ×
        (Fin (q * w) → Fin m → F) × (Fin (q * w) → HPNCoins F m e k) =>
      (hpnRed F q w A).guess x.1 (fun α => (x.2.2.2.1 α,
        hpnSample F pts x.2.1 x.2.2.1.1 (x.2.2.2.1 α) (x.2.2.2.2 α))) = true))
    (prob (fun x : A.Ω × Equiv.Perm ((Fin m → F) × F) × (Fin q → Fin k → Fin m → F) =>
      ((A.run x.1 (fun y => x.2.1 (y, 0))).run
        (capOracle q (fun (_ : Fin m → F) (u : Fin k → Fin m → F) => u) x.2.2) 0).1 = true))
  have t2 := abs_sub_le
    (prob (fun x : (hpnRed F q w A).Ω × Equiv.Perm (Fin m → F) × TSet k r ×
        (Fin (q * w) → Fin m → F) × (Fin (q * w) → HPNCoins F m e k) =>
      (hpnRed F q w A).guess x.1 (fun α => (x.2.2.2.1 α,
        hpnSample F pts x.2.1 x.2.2.1.1 (x.2.2.2.1 α) (x.2.2.2.2 α))) = true))
    (prob (fun x : (hpnRed F q w A).Ω × (Fin (q * w) → Fin m → F) ×
        (Fin (q * w) → Fin k → Fin m → F) =>
      (hpnRed F q w A).guess x.1 (fun α => (x.2.1 α, x.2.2 α)) = true))
    (prob (fun x : A.Ω × Equiv.Perm ((Fin m → F) × F) × (Fin q → Fin k → Fin m → F) =>
      ((A.run x.1 (fun y => x.2.1 (y, 0))).run
        (capOracle q (fun (_ : Fin m → F) (u : Fin k → Fin m → F) => u) x.2.2) 0).1 = true))
  rw [abs_sub_comm] at hI
  linarith

end CityOLDC

open CityOLDC in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (m e k r q w : ℕ)
    (pts : Fin k → F) (P : MvPolynomial (Fin m) F) (A : HPNSchemeAdv F m k) :
    advHPNScheme F m e k r q pts P A ≤
      advHPN F m e k r (q * w) pts (hpnRed F q w A) +
        2 * q * (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w :=
  CityOLDC.hpn_depir' F m e k r q w pts P A
