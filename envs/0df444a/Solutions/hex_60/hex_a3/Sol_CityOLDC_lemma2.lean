-- Prove2me | solution 1 for CityOLDC.lemma2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:38:09.992642+00:00
-- url     : https://prove2.me/submissions/425abf7d-66e4-4850-884d-c4111b80128a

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

open CityOLDC in
theorem solution (n t : ℕ) (ht : 1 ≤ t) (μ : (Fin n → Bool) → ℝ) (hμ : IsDist μ)
    (hind : TWise μ t) (ε : ℝ) (hε : ∀ i, 1 - ε ≤ marg μ i true) :
    |∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), μ x -
        ∏ i, marg μ i true| ≤ 2 * n * ((n : ℝ) ^ 2 * ε) ^ (t - 1) :=
  CityOLDC.lemma2' n t ht μ hμ hind ε hε
