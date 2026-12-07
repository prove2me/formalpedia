-- Prove2me | solution 1 for PlatformCournot.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:03:35.969755+00:00
-- url     : https://prove2.me/submissions/dcc77f94-e140-4122-8f62-9d82f4469018

import Mathlib
import Definitions.hex_94.hex_77.Def_PlatformCournot_Assumption1
import Definitions.hex_95.hex_ac.Def_PlatformCournot_IsNash
import Definitions.hex_b5.hex_d3.Def_PlatformCournot_potential
import Definitions.hex_fc.hex_42.Def_PlatformCournot_feasibleProfiles

open PlatformCournot

private lemma integral_price {m : ℕ} (D : AffineDemand m) (j : Fin m) (d : ℝ) :
    ∫ z in (0 : ℝ)..d, D.price j z = D.α j * d - D.β j * d ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt (fun z => D.α j * z - D.β j * z ^ 2 / 2) (D.price j x) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℝ => D.α j * z) (D.α j * 1) x :=
      (hasDerivAt_id x).const_mul (D.α j)
    have h2 : HasDerivAt (fun z : ℝ => D.β j * z ^ 2 / 2) (D.β j * (2 * x ^ 1) / 2) x :=
      (((hasDerivAt_pow 2 x).const_mul (D.β j)).div_const 2)
    have hsub := h1.sub h2
    have heq : D.α j * 1 - D.β j * (2 * x ^ 1) / 2 = D.price j x := by
      unfold AffineDemand.price; ring
    rwa [heq] at hsub
  have hint : IntervalIntegrable (fun z => D.price j z) MeasureTheory.volume 0 d := by
    apply Continuous.intervalIntegrable
    unfold AffineDemand.price
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma potential_eq {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (q : Fin n → Fin m → ℝ) :
    potential D C q =
      (∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2 / 2 -
        ∑ i, D.β j * q i j ^ 2 / 2)) - ∑ i, C i (supply q i) := by
  unfold potential socialWelfare
  simp_rw [integral_price]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib]
  ring

private lemma demand_update {n m : ℕ} (q : Fin n → Fin m → ℝ) (i : Fin n) (x : Fin m → ℝ)
    (j : Fin m) :
    demand (Function.update q i x) j = x j + ∑ k ∈ Finset.univ.erase i, q k j := by
  unfold demand
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma demand_split {n m : ℕ} (q : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) :
    demand q j = q i j + ∑ k ∈ Finset.univ.erase i, q k j := by
  unfold demand
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

private lemma potential_update_sub {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (q : Fin n → Fin m → ℝ) (i : Fin n) (x : Fin m → ℝ) :
    potential D C (Function.update q i x) - potential D C q =
      payoff D C (Function.update q i x) i - payoff D C q i := by
  rw [potential_eq, potential_eq]
  unfold payoff
  have hcost :
      (∑ k, C k (supply (Function.update q i x) k)) - (∑ k, C k (supply q k)) =
        C i (supply (Function.update q i x) i) - C i (supply q i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun k => C k (supply q k)) (Finset.mem_univ i)]
    have hrest :
        ∑ k ∈ Finset.univ.erase i, C k (supply (Function.update q i x) k) =
          ∑ k ∈ Finset.univ.erase i, C k (supply q k) := by
      apply Finset.sum_congr rfl
      intro k hk
      unfold supply
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    linarith
  have hrev :
      (∑ j, (D.α j * demand (Function.update q i x) j -
          D.β j * demand (Function.update q i x) j ^ 2 / 2 -
          ∑ k, D.β j * (Function.update q i x) k j ^ 2 / 2)) -
        (∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2 / 2 -
          ∑ k, D.β j * q k j ^ 2 / 2)) =
      (∑ j, Function.update q i x i j * D.price j (demand (Function.update q i x) j)) -
        (∑ j, q i j * D.price j (demand q j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [demand_update, demand_split q i j]
    rw [← Finset.add_sum_erase Finset.univ (fun k => D.β j * (Function.update q i x) k j ^ 2 / 2)
          (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase Finset.univ (fun k => D.β j * q k j ^ 2 / 2) (Finset.mem_univ i)]
    have hqrest :
        ∑ k ∈ Finset.univ.erase i, D.β j * (Function.update q i x) k j ^ 2 / 2 =
          ∑ k ∈ Finset.univ.erase i, D.β j * q k j ^ 2 / 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hqrest]
    simp only [Function.update_self, AffineDemand.price]
    ring
  linarith

private lemma potential_sub_identity {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (q q' : Fin n → Fin m → ℝ) :
    potential D C q' - potential D C q =
      (∑ i, ((∑ j, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
        (C i (supply q' i) - C i (supply q i)))) -
      ∑ j, D.β j / 2 * ((demand q' j - demand q j) ^ 2 + ∑ i, (q' i j - q i j) ^ 2) := by
  rw [potential_eq, potential_eq]
  have hterm : ∀ j : Fin m,
      (D.α j * demand q' j - D.β j * demand q' j ^ 2 / 2 - ∑ i, D.β j * q' i j ^ 2 / 2) -
        (D.α j * demand q j - D.β j * demand q j ^ 2 / 2 - ∑ i, D.β j * q i j ^ 2 / 2) =
      (∑ i, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
        D.β j / 2 * ((demand q' j - demand q j) ^ 2 + ∑ i, (q' i j - q i j) ^ 2) := by
    intro j
    have hd : ∑ i, (q' i j - q i j) = demand q' j - demand q j := by
      unfold demand
      rw [Finset.sum_sub_distrib]
    have hlin :
        ∑ i, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j) =
          (demand q' j - demand q j) * (D.α j - D.β j * demand q j) -
            D.β j * ∑ i, (q' i j - q i j) * q i j := by
      have h1 : ∀ i, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j) =
          (q' i j - q i j) * (D.α j - D.β j * demand q j) - D.β j * ((q' i j - q i j) * q i j) := by
        intro i; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hd]
    have hsq :
        (∑ i, D.β j * q' i j ^ 2 / 2) - (∑ i, D.β j * q i j ^ 2 / 2) =
          D.β j * (∑ i, (q' i j - q i j) * q i j) + D.β j / 2 * ∑ i, (q' i j - q i j) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hlin]
    linarith
  have hsum :
      (∑ j, (D.α j * demand q' j - D.β j * demand q' j ^ 2 / 2 - ∑ i, D.β j * q' i j ^ 2 / 2)) -
        (∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2 / 2 - ∑ i, D.β j * q i j ^ 2 / 2)) =
      (∑ j, ∑ i, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
        ∑ j, D.β j / 2 * ((demand q' j - demand q j) ^ 2 + ∑ i, (q' i j - q i j) ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hterm j
  have hcost :
      ∑ i, (C i (supply q' i) - C i (supply q i)) =
        (∑ i, C i (supply q' i)) - ∑ i, C i (supply q i) := Finset.sum_sub_distrib _ _
  have hcomm :
      ∑ i, ((∑ j, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
        (C i (supply q' i) - C i (supply q i))) =
      (∑ j, ∑ i, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
        ∑ i, (C i (supply q' i) - C i (supply q i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
  linarith

private lemma nash_first_order {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC : Assumption1 C) (E : Set (Fin n × Fin m)) (q : Fin n → Fin m → ℝ)
    (hq : IsNash D C E q) (q' : Fin n → Fin m → ℝ) (hq' : q' ∈ feasibleProfiles E) (i : Fin n) :
    (∑ j, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
      (C i (supply q' i) - C i (supply q i)) ≤ 0 := by
  set A := (∑ j, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
      (C i (supply q' i) - C i (supply q i))
  set B := ∑ j, D.β j * (q' i j - q i j) ^ 2
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (le_of_lt (D.β_pos j)) (sq_nonneg _)
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → A ≤ t * B := by
    intro t ht0 ht1
    let x : Fin m → ℝ := fun j => (1 - t) * q i j + t * q' i j
    have hx : x ∈ feasibleSupply E i := by
      intro j
      have hqi := hq.1 i j
      have hq'i := hq' i j
      constructor
      · exact add_nonneg (mul_nonneg (by linarith) hqi.1) (mul_nonneg (le_of_lt ht0) hq'i.1)
      · intro hnot
        simp only [x, hqi.2 hnot, hq'i.2 hnot, mul_zero, add_zero]
    have hpay : payoff D C (Function.update q i x) i - payoff D C q i ≤ 0 := by
      have := hq.2 i x hx
      linarith
    have hsup : supply (Function.update q i x) i = (1 - t) * supply q i + t * supply q' i := by
      unfold supply
      simp only [Function.update_self, x, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconv : C i (supply (Function.update q i x) i) - C i (supply q i) ≤
        t * (C i (supply q' i) - C i (supply q i)) := by
      rw [hsup]
      have hc := (hC i).1.2 (Set.mem_univ (supply q i)) (Set.mem_univ (supply q' i))
        (by linarith : 0 ≤ 1 - t) (le_of_lt ht0) (by ring)
      simp only [smul_eq_mul] at hc
      linarith
    have hrev :
        (∑ j, Function.update q i x i j * D.price j (demand (Function.update q i x) j)) -
          (∑ j, q i j * D.price j (demand q j)) =
        t * (∑ j, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
          t ^ 2 * B := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hd : demand (Function.update q i x) j = demand q j + t * (q' i j - q i j) := by
        rw [demand_update, demand_split q i j]
        simp only [x]
        ring
      rw [hd]
      simp only [Function.update_self, AffineDemand.price, x]
      ring
    unfold payoff at hpay
    have hineq : t * A - t ^ 2 * B ≤ 0 := by
      dsimp only [A]
      linarith
    have : t * (A - t * B) ≤ 0 := by linarith
    have : A - t * B ≤ 0 := nonpos_of_mul_nonpos_right this ht0
    linarith
  by_contra hA
  push Not at hA
  let t : ℝ := min 1 (A / (2 * (B + 1)))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hA (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ A / (2 * (B + 1)) := min_le_right _ _
  have hAB : A ≤ t * B := hstep t ht0 ht1
  have h1 : t * B ≤ t * (B + 1) := by nlinarith
  have h2 : t * (B + 1) ≤ A / 2 := by
    have hpos : (0 : ℝ) < B + 1 := by linarith
    have := mul_le_mul_of_nonneg_right ht2 (le_of_lt hpos)
    have hsimp : A / (2 * (B + 1)) * (B + 1) = A / 2 := by field_simp
    linarith
  linarith

private lemma potential_sub_le_of_isNash {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC : Assumption1 C) (E : Set (Fin n × Fin m)) (q : Fin n → Fin m → ℝ)
    (hq : IsNash D C E q) (q' : Fin n → Fin m → ℝ) (hq' : q' ∈ feasibleProfiles E) :
    potential D C q' - potential D C q ≤
      - ∑ j, D.β j / 2 * ((demand q' j - demand q j) ^ 2 + ∑ i, (q' i j - q i j) ^ 2) := by
  rw [potential_sub_identity]
  have hsum :
      ∑ i, ((∑ j, (q' i j - q i j) * (D.α j - D.β j * demand q j - D.β j * q i j)) -
        (C i (supply q' i) - C i (supply q i))) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => nash_first_order D C hC E q hq q' hq' i)
  linarith

private lemma isNash_iff_max_potential {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC : Assumption1 C) (E : Set (Fin n × Fin m)) (q : Fin n → Fin m → ℝ) :
    IsNash D C E q ↔
      (q ∈ feasibleProfiles E ∧ ∀ q' ∈ feasibleProfiles E, potential D C q' ≤ potential D C q) := by
  constructor
  · intro hq
    refine ⟨hq.1, fun q' hq' => ?_⟩
    have hle := potential_sub_le_of_isNash D C hC E q hq q' hq'
    have hnonneg :
        0 ≤ ∑ j, D.β j / 2 * ((demand q' j - demand q j) ^ 2 + ∑ i, (q' i j - q i j) ^ 2) := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (div_nonneg (le_of_lt (D.β_pos j)) (by norm_num))
      exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    linarith
  · rintro ⟨hqfeas, hmax⟩
    refine ⟨hqfeas, fun i x hx => ?_⟩
    have hupd : Function.update q i x ∈ feasibleProfiles E := by
      intro k
      by_cases hki : k = i
      · subst hki; simpa using hx
      · simpa [Function.update_of_ne hki] using hqfeas k
    have hle := hmax (Function.update q i x) hupd
    have hsub := potential_update_sub D C q i x
    linarith

private lemma isNash_unique {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC : Assumption1 C) (E : Set (Fin n × Fin m)) {q q' : Fin n → Fin m → ℝ}
    (hq : IsNash D C E q) (hq' : IsNash D C E q') : q' = q := by
  have h1 := potential_sub_le_of_isNash D C hC E q hq q' hq'.1
  have h2 := ((isNash_iff_max_potential D C hC E q').mp hq').2 q hq.1
  have hzero :
      ∑ j, D.β j / 2 * ((demand q' j - demand q j) ^ 2 + ∑ i, (q' i j - q i j) ^ 2) = 0 := by
    have hnonneg :
        0 ≤ ∑ j, D.β j / 2 * ((demand q' j - demand q j) ^ 2 + ∑ i, (q' i j - q i j) ^ 2) := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (div_nonneg (le_of_lt (D.β_pos j)) (by norm_num))
      exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    linarith
  funext i j
  have hterm :
      D.β j / 2 * ((demand q' j - demand q j) ^ 2 + ∑ k, (q' k j - q k j) ^ 2) = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (div_nonneg (le_of_lt (D.β_pos k)) (by norm_num))
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun l _ => sq_nonneg _))))).mp hzero
    exact this j (Finset.mem_univ j)
  have hpos : 0 < D.β j / 2 := div_pos (D.β_pos j) (by norm_num)
  have hsum0 : (demand q' j - demand q j) ^ 2 + ∑ k, (q' k j - q k j) ^ 2 = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos)
  have hsqsum0 : ∑ k, (q' k j - q k j) ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∑ k, (q' k j - q k j) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    nlinarith [sq_nonneg (demand q' j - demand q j)]
  have hsq0 : (q' i j - q i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsqsum0 i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp hsq0]

private lemma exists_max_potential {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ)
    (hC : Assumption1 C) (E : Set (Fin n × Fin m)) :
    ∃ q ∈ feasibleProfiles E, ∀ q' ∈ feasibleProfiles E, potential D C q' ≤ potential D C q := by
  have hcont : Continuous (potential D C) := by
    have heq : potential D C = fun q =>
        (∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2 / 2 -
          ∑ i, D.β j * q i j ^ 2 / 2)) - ∑ i, C i (supply q i) := by
      funext q; exact potential_eq D C q
    rw [heq]
    have hCcont : ∀ i, Continuous (C i) := by
      intro i
      apply continuousOn_univ.mp
      have := (hC i).1.continuousOn
      simpa [interior_univ] using this
    have hdem : ∀ j, Continuous (fun q : Fin n → Fin m → ℝ => demand q j) := by
      intro j; unfold demand; fun_prop
    have hsup : ∀ i, Continuous (fun q : Fin n → Fin m → ℝ => supply q i) := by
      intro i; unfold supply; fun_prop
    apply Continuous.sub
    · apply continuous_finsetSum
      intro j _
      apply Continuous.sub
      · apply Continuous.sub
        · exact continuous_const.mul (hdem j)
        · exact (continuous_const.mul ((hdem j).pow 2)).div_const 2
      · apply continuous_finsetSum
        intro i _
        have hqij : Continuous (fun q : Fin n → Fin m → ℝ => q i j) := by fun_prop
        exact (continuous_const.mul (hqij.pow 2)).div_const 2
    · apply continuous_finsetSum
      intro i _
      exact (hCcont i).comp (hsup i)
  let U : ℝ := ∑ j, D.α j ^ 2 / (2 * D.β j)
  have hU_nonneg : 0 ≤ U :=
    Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (by linarith [D.β_pos j]))
  have hupper : ∀ q, potential D C q ≤ U - ∑ j, ∑ i, D.β j * q i j ^ 2 / 2 := by
    intro q
    rw [potential_eq]
    have hcost : 0 ≤ ∑ i, C i (supply q i) :=
      Finset.sum_nonneg (fun i _ => (hC i).2.2.2 _)
    have hquad : ∀ j, D.α j * demand q j - D.β j * demand q j ^ 2 / 2 ≤
        D.α j ^ 2 / (2 * D.β j) := by
      intro j
      have hb : 0 < D.β j := D.β_pos j
      have hsq : 0 ≤ D.β j / 2 * (demand q j - D.α j / D.β j) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hid : D.α j ^ 2 / (2 * D.β j) - (D.α j * demand q j - D.β j * demand q j ^ 2 / 2) =
          D.β j / 2 * (demand q j - D.α j / D.β j) ^ 2 := by
        field_simp
        ring
      linarith
    have hsum :
        ∑ j, (D.α j * demand q j - D.β j * demand q j ^ 2 / 2 - ∑ i, D.β j * q i j ^ 2 / 2) ≤
          U - ∑ j, ∑ i, D.β j * q i j ^ 2 / 2 := by
      rw [Finset.sum_sub_distrib]
      have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hquad j)
      linarith
    linarith
  let R : Fin m → ℝ := fun j => Real.sqrt (2 * U / D.β j) + 1
  have hR_pos : ∀ j, 0 < R j := fun j => by
    dsimp only [R]; linarith [Real.sqrt_nonneg (2 * U / D.β j)]
  let box : Set (Fin n → Fin m → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun j => Set.Icc 0 (R j)))
  let K : Set (Fin n → Fin m → ℝ) := feasibleProfiles E ∩ box
  have h0_feas : (0 : Fin n → Fin m → ℝ) ∈ feasibleProfiles E := by
    intro i j
    exact ⟨le_refl 0, fun _ => rfl⟩
  have h0_K : (0 : Fin n → Fin m → ℝ) ∈ K := by
    refine ⟨h0_feas, ?_⟩
    intro i _ j _
    exact ⟨le_refl 0, le_of_lt (hR_pos j)⟩
  have h0_pot : potential D C 0 = 0 := by
    rw [potential_eq]
    have hc0 : ∀ i, C i (supply (0 : Fin n → Fin m → ℝ) i) = 0 := by
      intro i
      have : supply (0 : Fin n → Fin m → ℝ) i = 0 := by unfold supply; simp
      rw [this]
      exact (hC i).2.2.1 0 (le_refl 0)
    have hd0 : ∀ j, demand (0 : Fin n → Fin m → ℝ) j = 0 := by
      intro j; unfold demand; simp
    simp [hc0, hd0]
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun j => isCompact_Icc))
  have hfeas_closed : IsClosed (feasibleProfiles E) := by
    have heq : feasibleProfiles E =
        (⋂ i, ⋂ j, {q : Fin n → Fin m → ℝ | 0 ≤ q i j}) ∩
        (⋂ i, ⋂ j, ⋂ (_ : (i, j) ∉ E), {q : Fin n → Fin m → ℝ | q i j = 0}) := by
      ext q
      simp only [feasibleProfiles, feasibleSupply, Set.mem_setOf_eq, Set.mem_inter_iff,
        Set.mem_iInter]
      exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩,
        fun ⟨h1, h2⟩ i j => ⟨h1 i j, h2 i j⟩⟩
    rw [heq]
    apply IsClosed.inter
    · apply isClosed_iInter; intro i; apply isClosed_iInter; intro j
      exact isClosed_le continuous_const (by fun_prop)
    · apply isClosed_iInter; intro i; apply isClosed_iInter; intro j
      apply isClosed_iInter; intro _
      exact isClosed_eq (by fun_prop) continuous_const
  have hK_compact : IsCompact K := hbox_compact.inter_left hfeas_closed
  obtain ⟨q, hqK, hqmax⟩ := hK_compact.exists_isMaxOn ⟨0, h0_K⟩ hcont.continuousOn
  refine ⟨q, hqK.1, fun q' hq' => ?_⟩
  by_cases hq'box : q' ∈ box
  · exact hqmax ⟨hq', hq'box⟩
  · have hq0 : 0 ≤ potential D C q := by
      have h0le : potential D C 0 ≤ potential D C q := hqmax h0_K
      linarith [h0_pot]
    have hex : ∃ i j, R j < q' i j := by
      by_contra hall
      push Not at hall
      apply hq'box
      intro i _ j _
      exact ⟨(hq' i j).1, hall i j⟩
    obtain ⟨i₀, j₀, hgt⟩ := hex
    have hterm_ge : U < D.β j₀ * q' i₀ j₀ ^ 2 / 2 := by
      have hsqrt_lt : Real.sqrt (2 * U / D.β j₀) < q' i₀ j₀ := by
        dsimp only [R] at hgt; linarith
      have hsq_lt : (Real.sqrt (2 * U / D.β j₀)) ^ 2 < q' i₀ j₀ ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 * U / D.β j₀)]
      have hsq_eq : (Real.sqrt (2 * U / D.β j₀)) ^ 2 = 2 * U / D.β j₀ :=
        Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt (D.β_pos j₀)))
      rw [hsq_eq] at hsq_lt
      have hb : 0 < D.β j₀ := D.β_pos j₀
      have hmul := mul_lt_mul_of_pos_left hsq_lt hb
      have hsimp : D.β j₀ * (2 * U / D.β j₀) = 2 * U := by field_simp
      linarith
    have hsum_ge : D.β j₀ * q' i₀ j₀ ^ 2 / 2 ≤ ∑ j, ∑ i, D.β j * q' i j ^ 2 / 2 := by
      have hinner : D.β j₀ * q' i₀ j₀ ^ 2 / 2 ≤ ∑ i, D.β j₀ * q' i j₀ ^ 2 / 2 :=
        Finset.single_le_sum (f := fun i => D.β j₀ * q' i j₀ ^ 2 / 2)
          (fun i _ => div_nonneg (mul_nonneg (le_of_lt (D.β_pos j₀)) (sq_nonneg _)) (by norm_num))
          (Finset.mem_univ i₀)
      have houter : (∑ i, D.β j₀ * q' i j₀ ^ 2 / 2) ≤ ∑ j, ∑ i, D.β j * q' i j ^ 2 / 2 :=
        Finset.single_le_sum (f := fun j => ∑ i, D.β j * q' i j ^ 2 / 2)
          (fun j _ => Finset.sum_nonneg (fun i _ => div_nonneg
            (mul_nonneg (le_of_lt (D.β_pos j)) (sq_nonneg _)) (by norm_num)))
          (Finset.mem_univ j₀)
      linarith
    linarith [hupper q']

theorem solution {n m : ℕ} (D : AffineDemand m) (C : Fin n → ℝ → ℝ) (hC : Assumption1 C)
    (E : Set (Fin n × Fin m)) :
    (∃! q, IsNash D C E q) ∧
      ∀ q, IsNash D C E q ↔
        (q ∈ feasibleProfiles E ∧ ∀ q' ∈ feasibleProfiles E, potential D C q' ≤ potential D C q) := by
  have hiff := isNash_iff_max_potential D C hC E
  refine ⟨?_, hiff⟩
  obtain ⟨q, hqfeas, hqmax⟩ := exists_max_potential D C hC E
  refine ⟨q, (hiff q).mpr ⟨hqfeas, hqmax⟩, fun q' hq' => ?_⟩
  exact isNash_unique D C hC E ((hiff q).mpr ⟨hqfeas, hqmax⟩) hq'
