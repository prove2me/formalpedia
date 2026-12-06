-- Prove2me | solution 1 for PvsNP.finite_affine_interval_and_residue_guard
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T00:03:03.420751+00:00
-- url     : https://prove2.me/submissions/1dd3f18c-9e8b-4189-9261-2158105ae7e4

import Mathlib

set_option autoImplicit false

namespace PvsNP.TwoMarkerAffineRounds

/-- A coordinate in the periodic part of the finite controller's orbit. -/
def positionAt (period : ℕ) (start drift : ℤ) (offset : ℕ → ℤ) (t : ℕ) : ℤ :=
  start + (t / period : ℕ) * drift + offset (t % period)

theorem position_after_period (period t : ℕ) (positive : 0 < period)
    (start drift : ℤ) (offset : ℕ → ℤ) :
    positionAt period start drift offset (t + period) =
      positionAt period start drift offset t + drift := by
  unfold positionAt
  rw [Nat.add_div_right _ positive, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]
  ring

/-- Adding one cycle's decrement to the initial positive coordinate delays
its first zero crossing by one full cycle, with the same exit phase. -/
theorem first_boundary_after_shift (period t : ℕ) (positive : 0 < period)
    (start decrement : ℤ) (offset : ℕ → ℤ)
    (initialCycle : ∀ j < period, 0 < positionAt period (start + decrement) (-decrement) offset j)
    (before : ∀ j < t, 0 < positionAt period start (-decrement) offset j)
    (hit : positionAt period start (-decrement) offset t ≤ 0) :
    (∀ j < t + period, 0 < positionAt period (start + decrement) (-decrement) offset j) ∧
      positionAt period (start + decrement) (-decrement) offset (t + period) ≤ 0 ∧
      (t + period) % period = t % period := by
  have transfer (j : ℕ) :
      positionAt period (start + decrement) (-decrement) offset (j + period) =
        positionAt period start (-decrement) offset j := by
    rw [position_after_period _ _ positive]
    unfold positionAt
    ring
  refine ⟨?_, by rwa [transfer], Nat.add_mod_right _ _⟩
  intro j early
  by_cases firstCycle : j < period
  · exact initialCycle j firstCycle
  · let k := j - period
    have h : k + period = j := by omega
    have hk : k < t := by omega
    rw [← h, transfer]
    exact before k hk

theorem difference_after_rounds (u v : ℤ) (delta : ℕ → ℤ) (k : ℕ)
    (step : ∀ i < k, v * delta (i + 1) = u * delta i) :
    v ^ k * delta k = u ^ k * delta 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prior := ih (fun i hi => step i (by omega))
    calc
      v ^ (k + 1) * delta (k + 1) = v ^ k * (v * delta (k + 1)) := by
        rw [pow_succ, mul_assoc]
      _ = u * (v ^ k * delta k) := by rw [step k (by omega)]; ring
      _ = u ^ (k + 1) * delta 0 := by rw [prior, pow_succ]; ring

/-- When differences scale by a reduced rational u/v, simultaneous
divisibility along the first k+1 differences is one power divisibility. -/
theorem difference_divisibility (u v modulus : ℤ) (delta : ℕ → ℤ) (k : ℕ)
    (denominator : 0 < v) (modulusPositive : 0 < modulus) (reduced : IsCoprime v u)
    (step : ∀ i < k, v * delta (i + 1) = u * delta i) :
    (∀ i ≤ k, modulus ∣ delta i) ↔ modulus * v ^ k ∣ delta 0 := by
  constructor
  · intro all
    obtain ⟨a, ha⟩ := all 0 (Nat.zero_le _)
    obtain ⟨b, hb⟩ := all k le_rfl
    have scaled := difference_after_rounds u v delta k step
    have cancel : modulus * (v ^ k * b) = modulus * (u ^ k * a) := by
      simpa only [ha, hb, mul_left_comm] using scaled
    have products := mul_left_cancel₀ (ne_of_gt modulusPositive) cancel
    have divides : v ^ k ∣ u ^ k * a := ⟨b, products.symm⟩
    obtain ⟨c, hc⟩ := (reduced.pow_left.pow_right : IsCoprime (v ^ k) (u ^ k)).dvd_of_dvd_mul_left divides
    exact ⟨c, by rw [ha, hc, mul_assoc]⟩
  · rintro ⟨a, ha⟩ i hi
    have smaller : modulus * v ^ i ∣ delta 0 := by
      obtain ⟨b, hb⟩ := pow_dvd_pow v hi
      exact ⟨b * a, by rw [ha, hb]; ring⟩
    obtain ⟨b, hb⟩ := smaller
    have scaled := difference_after_rounds u v delta i (fun j hj => step j (hj.trans_le hi))
    have cancel : v ^ i * delta i = v ^ i * (modulus * (u ^ i * b)) := by
      rw [scaled, hb]
      ring
    exact ⟨u ^ i * b, mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt denominator)) cancel⟩

/-- A repeated affine step with a positive denominator satisfies the
congruence guard at every entrance exactly when a single power divides
the first difference, together with the initial congruence. -/
theorem round_congruences (u v modulus residue : ℤ) (x : ℕ → ℤ) (k : ℕ)
    (denominator : 0 < v) (modulusPositive : 0 < modulus) (reduced : IsCoprime v u)
    (step : ∀ i < k, v * (x (i + 2) - x (i + 1)) = u * (x (i + 1) - x i)) :
    (∀ i ≤ k + 1, modulus ∣ x i - residue) ↔
      (modulus ∣ x 0 - residue) ∧ (modulus * v ^ k ∣ x 1 - x 0) := by
  let delta := fun i => x (i + 1) - x i
  have h := difference_divisibility u v modulus delta k denominator modulusPositive reduced step
  constructor
  · intro all
    refine ⟨all 0 (Nat.zero_le _), h.mp ?_⟩
    intro i hi
    have hd := dvd_sub (all (i+1) (by omega)) (all i (by omega))
    change modulus ∣ x (i + 1) - x i
    have cancel : (x (i + 1) - residue) - (x i - residue) = x (i + 1) - x i := by ring
    simpa only [cancel] using hd
  · rintro ⟨initial, differences⟩ i hi
    have steps := h.mpr differences
    induction i with
    | zero => exact initial
    | succ i ih =>
      have edge : modulus ∣ x (i + 1) - x i := steps i (by omega)
      have total := dvd_add (ih (by omega)) edge
      have telescope : (x i - residue) + (x (i + 1) - x i) = x (i + 1) - residue := by ring
      simpa only [telescope] using total

/-- A nonnegative affine slope makes the successive values monotone in
one direction, so interval membership reduces to the two endpoints. -/
theorem round_interval_endpoints (u v lo hi : ℤ) (x : ℕ → ℤ) (k : ℕ)
    (numerator : 0 ≤ u) (denominator : 0 < v)
    (step : ∀ i : ℕ, i + 1 < k → v * (x (i + 2) - x (i + 1)) = u * (x (i + 1) - x i)) :
    (∀ i ≤ k, lo ≤ x i ∧ x i ≤ hi) ↔
      (lo ≤ x 0 ∧ x 0 ≤ hi) ∧ (lo ≤ x k ∧ x k ≤ hi) := by
  constructor
  · exact fun all => ⟨all 0 (Nat.zero_le _), all k le_rfl⟩
  · rintro ⟨start, finish⟩ i inside
    by_cases rises : x 0 ≤ x 1
    · have grows : ∀ j < k, x j ≤ x (j + 1) := by
        intro j jBelow
        induction j with
        | zero => exact rises
        | succ j ih =>
          have next : 0 ≤ v * (x (j + 2) - x (j + 1)) := by
            rw [step j (by omega)]
            exact mul_nonneg numerator (sub_nonneg.mpr (ih (by omega)))
          by_contra! descends
          exact (not_lt_of_ge next) (mul_neg_of_pos_of_neg denominator (sub_neg.mpr descends))
      have monotone : MonotoneOn x (Set.Iic k) :=
        monotoneOn_of_le_add_one Set.ordConnected_Iic (fun j _ _ next => grows j (by
          have bound : j + 1 ≤ k := next
          omega))
      exact ⟨start.1.trans (monotone (Nat.zero_le _) inside (Nat.zero_le _)),
        (monotone inside (Set.mem_Iic.mpr le_rfl) inside).trans finish.2⟩
    · have falls : ∀ j < k, x (j + 1) ≤ x j := by
        intro j jBelow
        induction j with
        | zero => exact le_of_lt (lt_of_not_ge rises)
        | succ j ih =>
          have next : v * (x (j + 2) - x (j + 1)) ≤ 0 := by
            rw [step j (by omega)]
            exact mul_nonpos_of_nonneg_of_nonpos numerator (sub_nonpos.mpr (ih (by omega)))
          by_contra! increases
          exact (not_lt_of_ge next) (mul_pos denominator (sub_pos.mpr increases))
      have antitone : AntitoneOn x (Set.Iic k) :=
        antitoneOn_of_add_one_le Set.ordConnected_Iic (fun j _ _ next => falls j (by
          have bound : j + 1 ≤ k := next
          omega))
      exact ⟨finish.1.trans (antitone inside (Set.mem_Iic.mpr le_rfl) inside),
        (antitone (Nat.zero_le _) inside (Nat.zero_le _)).trans start.2⟩

theorem affine_round_guard_check (u v modulus residue lo hi : ℤ) (x : ℕ → ℤ) (k : ℕ)
    (numerator : 0 ≤ u) (denominator : 0 < v) (modulusPositive : 0 < modulus)
    (reduced : IsCoprime v u)
    (step : ∀ i < k, v * (x (i + 2) - x (i + 1)) = u * (x (i + 1) - x i)) :
    (∀ i ≤ k + 1, (lo ≤ x i ∧ x i ≤ hi) ∧ modulus ∣ x i - residue) ↔
      ((lo ≤ x 0 ∧ x 0 ≤ hi) ∧ (lo ≤ x (k + 1) ∧ x (k + 1) ≤ hi)) ∧
      (modulus ∣ x 0 - residue) ∧ (modulus * v ^ k ∣ x 1 - x 0) := by
  constructor
  · intro all
    exact ⟨(round_interval_endpoints u v lo hi x (k + 1) numerator denominator
        (fun j hj => step j (by omega))).mp
      (fun i hi => (all i hi).1),
      (round_congruences u v modulus residue x k denominator modulusPositive reduced step).mp
        (fun i hi => (all i hi).2)⟩
  · rintro ⟨bounds, congruences⟩ i within
    exact ⟨(round_interval_endpoints u v lo hi x (k + 1) numerator denominator
        (fun j hj => step j (by omega))).mpr bounds i within,
      (round_congruences u v modulus residue x k denominator modulusPositive reduced step).mpr
        congruences i within⟩

end PvsNP.TwoMarkerAffineRounds

theorem solution (u v modulus residue lo hi : ℤ) (x : ℕ → ℤ) (k : ℕ)
    (numerator : 0 ≤ u) (denominator : 0 < v) (modulusPositive : 0 < modulus)
    (reduced : IsCoprime v u)
    (step : ∀ i < k, v * (x (i + 2) - x (i + 1)) = u * (x (i + 1) - x i)) :
    (∀ i ≤ k + 1, (lo ≤ x i ∧ x i ≤ hi) ∧ modulus ∣ x i - residue) ↔
      ((lo ≤ x 0 ∧ x 0 ≤ hi) ∧ (lo ≤ x (k + 1) ∧ x (k + 1) ≤ hi)) ∧
      (modulus ∣ x 0 - residue) ∧ (modulus * v ^ k ∣ x 1 - x 0) := by
  exact PvsNP.TwoMarkerAffineRounds.affine_round_guard_check
    u v modulus residue lo hi x k numerator denominator modulusPositive reduced step
