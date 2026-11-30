-- Prove2me | solution 1 for PvsNP.exists_sample_with_small_intersections_of_power
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T07:23:51.359345+00:00
-- url     : https://prove2.me/submissions/a3a7ef1e-f488-4922-ba73-e4c18a2d0bfe

import Mathlib

set_option autoImplicit false

namespace FixedSizeIntersectionProof

/-- Sampling only good elements is no more likely without replacement
than with replacement, with denominators cleared. -/
theorem choose_subset_fraction_le_power (good total draws : ℕ) (sizes : good ≤ total) :
    good.choose draws * total ^ draws ≤ total.choose draws * good ^ draws := by
  have factor (k : ℕ) : (good - k) * total ≤ (total - k) * good := by
    by_cases within : k ≤ good
    · have first : (good - k) * total + k * total = good * total := by
        rw [← Nat.add_mul, Nat.sub_add_cancel within]
      have second : (total - k) * good + k * good = good * total := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (within.trans sizes), Nat.mul_comm]
      have order := Nat.mul_le_mul_left k sizes
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : good ≤ k), Nat.zero_mul]
      exact Nat.zero_le _
  have comparison (k : ℕ) : good.descFactorial k * total ^ k ≤ total.descFactorial k * good ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.descFactorial_succ, Nat.pow_succ]
      calc
        _ = ((good - k) * total) * (good.descFactorial k * total ^ k) := by ac_rfl
        _ ≤ ((total - k) * good) * (total.descFactorial k * good ^ k) :=
          Nat.mul_le_mul (factor k) ih
        _ = _ := by ac_rfl
  have scaled := comparison draws
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc] at scaled
  exact Nat.le_of_mul_le_mul_left scaled (Nat.factorial_pos draws)

/-- A union bound over every forbidden `r`-point subset of each test set.
The sample is a set of a fixed size rather than a tuple with replacement. -/
theorem exists_sample_with_small_intersections {A Test : Type}
    [DecidableEq A] [DecidableEq Test]
    (ambient : Finset A) (tests : Finset Test) (observed : Test → Finset A)
    (r draws capacity : ℕ) (enoughDraws : r ≤ draws)
    (within : ∀ t ∈ tests, observed t ⊆ ambient)
    (bounded : ∀ t ∈ tests, (observed t).card ≤ capacity)
    (budget : tests.card * capacity.choose r * (ambient.card-r).choose (draws-r) <
      ambient.card.choose draws) :
    ∃ sample ∈ ambient.powersetCard draws,
      ∀ t ∈ tests, (sample ∩ observed t).card < r := by
  classical
  let choices := ambient.powersetCard draws
  let contains (tuple : Finset A) := choices.filter fun sample => tuple ⊆ sample
  let badFor (t : Test) := ((observed t).powersetCard r).biUnion contains
  let bad := tests.biUnion badFor
  have blockBound (t : Test) (seen : t ∈ tests) :
      (badFor t).card ≤ capacity.choose r * (ambient.card-r).choose (draws-r) := by
    calc
      _ ≤ ∑ tuple ∈ (observed t).powersetCard r, (contains tuple).card := Finset.card_biUnion_le
      _ ≤ ∑ _tuple ∈ (observed t).powersetCard r, (ambient.card-r).choose (draws-r) := by
        apply Finset.sum_le_sum
        intro tuple listed
        obtain ⟨subset, size⟩ := Finset.mem_powersetCard.mp listed
        exact le_of_eq (by
          change ((ambient.powersetCard draws).filter (tuple ⊆ ·)).card = _
          rw [Finset.card_filter_powersetCard_subset tuple ambient draws
            (subset.trans (within t seen)) (by simpa only [size] using enoughDraws), size])
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_choose r (bounded t seen))
  have badBound : bad.card ≤ tests.card * capacity.choose r * (ambient.card-r).choose (draws-r) := by
    calc
      _ ≤ ∑ t ∈ tests, (badFor t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ tests, capacity.choose r * (ambient.card-r).choose (draws-r) :=
        Finset.sum_le_sum blockBound
      _ = _ := by simp [Nat.mul_assoc]
  have badShort : bad.card < choices.card := by
    change bad.card < (ambient.powersetCard draws).card
    rw [Finset.card_powersetCard]
    exact badBound.trans_lt budget
  have outside : ∃ sample ∈ choices, sample ∉ bad := by
    by_contra! contained
    exact (not_le_of_gt badShort) (Finset.card_le_card contained)
  obtain ⟨sample, goodSize, hit⟩ := outside
  refine ⟨sample, goodSize, ?_⟩
  intro t listed
  by_contra! large
  obtain ⟨tuple, contained, size⟩ := Finset.exists_subset_card_eq large
  exact hit (Finset.mem_biUnion.mpr ⟨t, listed, Finset.mem_biUnion.mpr
    ⟨tuple, Finset.mem_powersetCard.mpr ⟨contained.trans Finset.inter_subset_right, size⟩,
      Finset.mem_filter.mpr ⟨goodSize, contained.trans Finset.inter_subset_left⟩⟩⟩)

/-- A sufficient power inequality for the integer union bound over all
fixed-size samples and all bad subsets from a family of test sets. -/
theorem small_intersection_choose_budget_of_power (total draws capacity tests r : ℕ)
    (rFits : r ≤ draws) (drawsFit : draws ≤ total)
    (powerBudget : tests * (capacity * draws)^r < total^r) :
    tests * capacity.choose r * (total-r).choose (draws-r) < total.choose draws := by
  have ratio := choose_subset_fraction_le_power draws total r drawsFit
  have allPositive : 0 < total.choose draws := Nat.choose_pos drawsFit
  have strict : tests * capacity.choose r * (draws.choose r * total^r) < total.choose r * total^r := by
    calc
      _ ≤ tests * capacity^r * (total.choose r * draws^r) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left tests (Nat.choose_le_pow capacity r)) ratio
      _ = total.choose r * (tests * (capacity * draws)^r) := by rw [Nat.mul_pow]; ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_left powerBudget (Nat.choose_pos (rFits.trans drawsFit))
  have counted : tests * capacity.choose r * (total-r).choose (draws-r) *
      (total.choose r * total^r) < total.choose draws * (total.choose r * total^r) := by
    calc
      _ = total.choose draws * (tests * capacity.choose r * (draws.choose r * total^r)) := by
        rw [show tests * capacity.choose r * (total-r).choose (draws-r) *
          (total.choose r * total^r) =
            (total.choose r * (total-r).choose (draws-r)) *
              (tests * capacity.choose r * total^r) by ac_rfl, ← Nat.choose_mul rFits]
        ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_left strict allPositive
  exact Nat.lt_of_mul_lt_mul_right counted

/-- Given a finite family of bounded-size test sets, choose one sample of
prescribed size meeting each test in fewer than `r` points. -/
theorem exists_sample_with_small_intersections_of_power {A Test : Type}
    [DecidableEq A] [DecidableEq Test]
    (ambient : Finset A) (tests : Finset Test) (observed : Test → Finset A)
    (r draws capacity : ℕ) (rFits : r ≤ draws) (drawsFit : draws ≤ ambient.card)
    (within : ∀ t ∈ tests, observed t ⊆ ambient)
    (bounded : ∀ t ∈ tests, (observed t).card ≤ capacity)
    (powerBudget : tests.card * (capacity * draws)^r < ambient.card^r) :
    ∃ sample ∈ ambient.powersetCard draws,
      ∀ t ∈ tests, (sample ∩ observed t).card < r := by
  exact exists_sample_with_small_intersections ambient tests observed r draws capacity rFits within bounded
    (small_intersection_choose_budget_of_power ambient.card draws capacity tests.card r rFits drawsFit powerBudget)

end FixedSizeIntersectionProof

theorem solution {A Test : Type}
    [DecidableEq A] [DecidableEq Test]
    (ambient : Finset A) (tests : Finset Test) (observed : Test → Finset A)
    (r draws capacity : ℕ) (rFits : r ≤ draws) (drawsFit : draws ≤ ambient.card)
    (within : ∀ t ∈ tests, observed t ⊆ ambient)
    (bounded : ∀ t ∈ tests, (observed t).card ≤ capacity)
    (powerBudget : tests.card * (capacity * draws)^r < ambient.card^r) :
    ∃ sample ∈ ambient.powersetCard draws,
      ∀ t ∈ tests, (sample ∩ observed t).card < r := by
  exact FixedSizeIntersectionProof.exists_sample_with_small_intersections_of_power ambient tests observed r draws capacity rFits drawsFit within bounded powerBudget
