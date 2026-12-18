-- Prove2me | solution 1 for RamanujanLostNotebook.PartV.entry_3_4_7
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T06:09:05.611691+00:00
-- url     : https://prove2.me/submissions/0411765a-ea8c-4763-9b8c-3173b2553796

import Mathlib
import Definitions.hex_6e.hex_80.Def_RamanujanLostNotebook_PartV_shared_mockF0
import Definitions.hex_bf.hex_1a.Def_RamanujanLostNotebook_PartV_shared_mockPhi0
import Definitions.hex_d0.hex_4a.Def_RamanujanLostNotebook_PartV_shared_rrG
import Definitions.hex_10.hex_3c.Def_RamanujanLostNotebook_PartV_shared_thetaPhi

open RamanujanLostNotebook.PartV

open Filter Topology Finset

noncomputable section

private def qpInf (a q : ℂ) : ℂ := ∏' n : ℕ, (1 - a * q ^ n)

private def invFac (q : ℂ) (n : ℕ) : ℂ := (qPoch q q n)⁻¹

variable {a b q z : ℂ}

private lemma sq_lt (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq (by decide)

private lemma pow_bound (hq : ‖q‖ ≤ 1) (n : ℕ) : ‖q ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hq

private lemma norm_mul_lt_unit (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ha

private lemma factor_ne (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    1 - a * q ^ n ≠ 0 := by
  have h := norm_mul_lt_unit ha (pow_bound hq.le n)
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

private lemma poch_ne (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) : qPoch a q n ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => factor_ne ha hq i

private lemma poch_step (a q : ℂ) (n : ℕ) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) :=
  prod_range_succ _ _

private lemma invFac_step (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) * invFac q (n + 1) = invFac q n := by
  unfold invFac
  rw [poch_step, pow_succ', mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (factor_ne hq hq n),
    one_mul]

private lemma qp_prod (a : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => (1 - a * q ^ n) := by
  simpa only [neg_mul, sub_eq_add_neg] using
    multipliable_one_add_of_summable
      ((summable_geometric_of_norm_lt_one hq).mul_left (-a)).norm

private lemma qp_ne (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) : qpInf a q ≠ 0 := by
  have hn : ∀ n : ℕ, 1 + -a * q ^ n ≠ 0 := by
    simpa only [neg_mul, sub_eq_add_neg] using factor_ne ha hq
  simpa only [qpInf, neg_mul, sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable hn
      ((summable_geometric_of_norm_lt_one hq).mul_left (-a)).norm

private lemma qp_lim (a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (qPoch a q) atTop (𝓝 (qpInf a q)) :=
  (qp_prod a hq).hasProd.tendsto_prod_nat

private lemma invFac_lim (hq : ‖q‖ < 1) :
    Tendsto (invFac q) atTop (𝓝 (qpInf q q)⁻¹) :=
  (qp_lim q hq).inv₀ (qp_ne hq hq)

private lemma qp_tail (a : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch a q n * qpInf (a * q ^ n) q = qpInf a q := by
  have ht : Multipliable fun i : ℕ => 1 - a * q ^ (i + n) := by
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using qp_prod (a * q ^ n) hq
  simpa only [qpInf, qPoch, pow_add, mul_assoc, mul_comm, mul_left_comm] using
    Multipliable.prod_mul_tprod_nat_mul' (f := fun i => 1 - a * q ^ i) (k := n) ht

private lemma qp_sign (a : ℂ) (hq : ‖q‖ < 1) :
    qpInf a q * qpInf (-a) q = qpInf (a ^ 2) (q ^ 2) := by
  unfold qpInf
  rw [← (qp_prod a hq).tprod_mul (qp_prod (-a) hq)]
  apply tprod_congr
  intro i
  rw [← pow_mul, Nat.mul_comm 2 i, pow_mul]
  ring

private lemma qp_pair (a : ℂ) (hq : ‖q‖ < 1) :
    qpInf a q = qpInf a (q ^ 2) * qpInf (a * q) (q ^ 2) := by
  have he : Multipliable fun i : ℕ => 1 - a * q ^ (2 * i) := by
    simpa only [pow_mul] using qp_prod a (sq_lt hq)
  have ho : Multipliable fun i : ℕ => 1 - a * q ^ (2 * i + 1) := by
    simpa only [pow_succ', pow_mul, mul_assoc] using qp_prod (a * q) (sq_lt hq)
  simpa only [qpInf, pow_succ', pow_mul, mul_assoc] using
    (tprod_even_mul_odd (f := fun i => 1 - a * q ^ i) he ho).symm

-- Euler's two expansions, obtained by iterating first-order equations.
private def evalSeries (f : ℕ → ℂ) (x : ℂ) : ℂ := ∑' n, f n * x ^ n

private lemma eval_summable {f : ℕ → ℂ} (hf : Summable f) (ha : ‖a‖ ≤ 1) :
    Summable fun n => f n * a ^ n := by
  apply hf.norm.of_norm_bounded
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_bound ha n)

private lemma eval_lim {f : ℕ → ℂ} (hf : Summable f) (hq : ‖q‖ < 1) :
    Tendsto (fun k : ℕ => evalSeries f (q ^ k)) atTop (𝓝 (f 0)) := by
  have h : evalSeries f 0 = f 0 := by
    simp [evalSeries, zero_pow_eq]
  rw [← h]
  unfold evalSeries
  refine tendsto_tsum_of_dominated_convergence hf.norm (fun n => ?_) (.of_forall ?_)
  · exact tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).pow n)
  · intro k n
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_bound (pow_bound hq.le k) n)

private lemma eval_diff {f : ℕ → ℂ} (hf : Summable f) (hq : ‖q‖ < 1)
    (ha : ‖a‖ ≤ 1) (b z : ℂ)
    (hs : ∀ n : ℕ, (1 - q ^ (n + 1)) * f (n + 1) = b * f n * z ^ n) :
    evalSeries f a - evalSeries f (a * q) = b * a * evalSeries f (a * z) := by
  have haq : ‖a * q‖ ≤ 1 := by rw [mul_comm]; exact (norm_mul_lt_unit hq ha).le
  have h₁ := eval_summable hf ha
  have h₂ := eval_summable hf haq
  unfold evalSeries
  rw [← h₁.tsum_sub h₂, (h₁.sub h₂).tsum_eq_zero_add, pow_zero, pow_zero, sub_self, zero_add,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_pow, mul_pow]
  linear_combination a ^ (n + 1) * hs n

private def geomTerm (q b : ℂ) (k : ℕ) : ℂ := b ^ k * invFac q k

private def squareTerm (q z : ℂ) (n : ℕ) : ℂ := q ^ (n ^ 2) * z ^ n * invFac (q ^ 2) n

private lemma geom_sum (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) : Summable (geomTerm q b) := by
  obtain ⟨C, hC⟩ := (invFac_lim hq).norm.bddAbove_range
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hb).mul_right C).of_norm_bounded
  intro k
  rw [geomTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (by positivity)

private lemma square_sum (hq : ‖q‖ < 1) (hz : ‖z‖ ≤ 1) : Summable (squareTerm q z) := by
  obtain ⟨C, hC⟩ := (invFac_lim (sq_lt hq)).norm.bddAbove_range
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right C).of_norm_bounded
  intro n
  rw [squareTerm, norm_mul, norm_mul, norm_pow]
  refine mul_le_mul ?_ (hC ⟨n, rfl⟩) (norm_nonneg _) (by positivity)
  exact (mul_le_of_le_one_right (by positivity) (pow_bound hz n)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow (by decide) n))

private lemma euler_inv (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) :
    ∑' n, geomTerm q b n = (qpInf b q)⁻¹ := by
  have hf := geom_sum hq hb
  have step (k : ℕ) : evalSeries (geomTerm q b) (q ^ k) =
      qPoch b q k * (∑' n, geomTerm q b n) := by
    induction k with
    | zero => simp [evalSeries, qPoch]
    | succ k ih =>
      have h := eval_diff hf hq (pow_bound hq.le k) b 1 (by
        intro n
        simp only [geomTerm, one_pow, mul_one, pow_succ]
        linear_combination b ^ n * b * invFac_step hq n)
      rw [mul_one, ih] at h
      rw [pow_succ, poch_step]
      linear_combination -h
  have h := tendsto_nhds_unique_of_eventuallyEq (eval_lim hf hq)
    ((qp_lim b hq).mul (tendsto_const_nhds (x := ∑' n, geomTerm q b n))) (.of_forall step)
  simp only [geomTerm, invFac, qPoch, range_zero, prod_empty, pow_zero, inv_one, mul_one] at h
  apply mul_left_cancel₀ (qp_ne hb hq)
  rw [mul_inv_cancel₀ (qp_ne hb hq)]
  exact h.symm

private lemma euler_prod (hq : ‖q‖ < 1) (hz : ‖z‖ ≤ 1) :
    ∑' n, squareTerm q z n = qpInf (-(z * q)) (q ^ 2) := by
  have hf := square_sum hq hz
  have hq₂ := sq_lt hq
  have step (k : ℕ) : qPoch (-(z * q)) (q ^ 2) k *
      evalSeries (squareTerm q z) ((q ^ 2) ^ k) = ∑' n, squareTerm q z n := by
    induction k with
    | zero => simp [qPoch, evalSeries]
    | succ k ih =>
      have h := eval_diff hf hq₂ (pow_bound hq₂.le k) (z * q) (q ^ 2) (by
        intro n
        unfold squareTerm
        rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_succ q (n ^ 2 + 2 * n),
          pow_add q (n ^ 2), pow_mul q 2 n, pow_succ z]
        linear_combination q ^ (n ^ 2) * (q ^ 2) ^ n * q * z ^ n * z * invFac_step hq₂ n)
      rw [← ih, pow_succ (q ^ 2) k, poch_step]
      linear_combination -qPoch (-(z * q)) (q ^ 2) k * h
  have h := tendsto_nhds_unique_of_eventuallyEq
    ((qp_lim (-(z * q)) hq₂).mul (eval_lim hf hq₂))
    (tendsto_const_nhds (x := ∑' n, squareTerm q z n)) (.of_forall step)
  simpa [squareTerm, invFac, qPoch] using h.symm

-- Expand the reciprocal tail of (b;q)_{dn}, then sum first over n.
private def transformed (q b z : ℂ) (d k : ℕ) : ℂ :=
  qpInf b q * (geomTerm q b k * qpInf (-(z * q) * q ^ (d * k)) (q ^ 2))

private lemma transform_sum (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) (d : ℕ) :
    HasSum (transformed q b z d)
      (∑' n, squareTerm q z n * qPoch b q (d * n)) := by
  let F (k n : ℕ) := geomTerm q b k * (squareTerm q z n * (q ^ (d * k)) ^ n)
  have hs : Summable (Function.uncurry F) := by
    refine ((geom_sum hq hb).norm.mul_of_nonneg (square_sum hq hz).norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded ?_
    rintro ⟨k, n⟩
    change ‖F k n‖ ≤ ‖geomTerm q b k‖ * ‖squareTerm q z n‖
    unfold F
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (norm_nonneg _) (pow_bound (pow_bound hq.le _) n)) (norm_nonneg _)
  have val : qpInf b q * (∑' k, ∑' n, F k n) =
      ∑' n, squareTerm q z n * qPoch b q (d * n) := by
    rw [← hs.tsum_comm, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hr := norm_mul_lt_unit hb (pow_bound hq.le (d * n))
    have inner : ∑' k, F k n = squareTerm q z n * (qpInf (b * q ^ (d * n)) q)⁻¹ := by
      rw [← euler_inv hq hr, ← tsum_mul_left]
      apply tsum_congr
      intro k
      unfold F geomTerm
      rw [mul_pow, ← pow_mul, ← pow_mul, show d * k * n = d * n * k by ring]
      ring
    rw [inner, ← qp_tail b hq (d * n)]
    have hn := qp_ne hr hq
    field_simp
  rw [← val]
  refine (hs.prod.hasSum.mul_left (qpInf b q)).congr_fun ?_
  intro k
  change transformed q b z d k = qpInf b q * ∑' n, F k n
  have hz' : ‖z * q ^ (d * k)‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hz (norm_nonneg _) (pow_bound hq.le _)
  unfold transformed F
  rw [show -(z * q) * q ^ (d * k) = -(z * q ^ (d * k) * q) by ring,
    ← euler_prod hq hz', tsum_mul_left]
  congr 2
  apply tsum_congr
  intro n
  unfold squareTerm
  rw [mul_pow]
  ring

private lemma poch_sign (q : ℂ) (n : ℕ) :
    qPoch q q n * qPoch (-q) q n = qPoch (q ^ 2) (q ^ 2) n := by
  unfold qPoch
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm 2 i, pow_mul]
  ring

private lemma poch_pair (q : ℂ) (n : ℕ) :
    qPoch q q (2 * n) = qPoch q (q ^ 2) n * qPoch (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    rw [Nat.mul_succ, poch_step, poch_step q q, ih, poch_step, poch_step (q ^ 2),
      pow_succ q (2 * n), pow_mul]
    ring

private lemma mock_sum (hq : ‖q‖ < 1) :
    HasSum (transformed q q 1 1) (mockF0 q) := by
  have h : mockF0 q = ∑' n, squareTerm q 1 n * qPoch q q (1 * n) := by
    apply tsum_congr
    intro n
    rw [squareTerm, invFac, one_pow, mul_one, one_mul, ← poch_sign]
    have hn := poch_ne hq hq n
    rw [div_eq_mul_inv, mul_inv_rev]
    field_simp
  rw [h]
  exact transform_sum hq hq (by simp) 1

private lemma rogers_sum (hq : ‖q‖ < 1) :
    HasSum (transformed q (-q) 1 1) (rrG q) := by
  have h : rrG q = ∑' n, squareTerm q 1 n * qPoch (-q) q (1 * n) := by
    apply tsum_congr
    intro n
    rw [squareTerm, invFac, one_pow, mul_one, one_mul, ← poch_sign]
    have hn := poch_ne (show ‖-q‖ < 1 by simpa) hq n
    rw [div_eq_mul_inv, mul_inv_rev]
    field_simp
  rw [h]
  exact transform_sum hq (by simpa) (by simp) 1

private lemma phi_sum (hq : ‖q‖ < 1) :
    HasSum (transformed q q (-1) 2) (mockPhi0 (-q)) := by
  have h : mockPhi0 (-q) = ∑' n, squareTerm q (-1) n * qPoch q q (2 * n) := by
    apply tsum_congr
    intro n
    rw [neg_neg, neg_sq, neg_pow, neg_one_pow_congr (m := n ^ 2) (n := n) (by simp [Nat.even_pow]),
      squareTerm, invFac, poch_pair]
    have hn := poch_ne (sq_lt hq) (sq_lt hq) n
    field_simp
  rw [h]
  exact transform_sum hq hq (by simp) 2

private lemma qp_invFac (hq : ‖q‖ < 1) (n : ℕ) :
    qpInf q q * invFac q n = qpInf (q * q ^ n) q := by
  rw [← qp_tail q hq n, invFac, mul_right_comm, mul_inv_cancel₀ (poch_ne hq hq n), one_mul]

private lemma transformed_even (hq : ‖q‖ < 1) (k : ℕ) :
    transformed q q 1 1 (2 * k) = transformed (q ^ 2) (q ^ 2) (-1) 2 k := by
  unfold transformed geomTerm
  simp only [one_mul, neg_neg, neg_mul]
  rw [show q ^ (2 * k) = (q ^ 2) ^ k by rw [pow_mul]]
  have h : qpInf q q * invFac q (2 * k) * qpInf (-(q * (q ^ 2) ^ k)) (q ^ 2) =
      qpInf (q ^ 2) (q ^ 2) * invFac (q ^ 2) k *
        qpInf (q ^ 2 * (q ^ 2) ^ (2 * k)) ((q ^ 2) ^ 2) := by
    rw [qp_invFac hq, qp_invFac (sq_lt hq), pow_mul q 2 k, qp_pair _ hq,
      mul_right_comm, qp_sign _ (sq_lt hq), mul_comm]
    rw [show q * (q ^ 2) ^ k * q = q ^ 2 * (q ^ 2) ^ k by ring,
      show (q * (q ^ 2) ^ k) ^ 2 = q ^ 2 * (q ^ 2) ^ (2 * k) by
        rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]]
  linear_combination (q ^ 2) ^ k * h

-- A finite version of Gauss's theta quotient. Extend 1/(q;q)_{N-n}
-- by zero past N so the two boundary terms telescope as well.
private def backwardFac (q : ℂ) (N n : ℕ) : ℂ :=
  if n ≤ N then invFac q (N - n) else 0

private lemma backward_step (hq : ‖q‖ < 1) (N n : ℕ) :
    backwardFac q N n = (1 - q ^ (N + 1 - n)) * backwardFac q (N + 1) n := by
  by_cases h : n ≤ N
  · simp only [backwardFac, if_pos h, if_pos (show n ≤ N + 1 by omega),
      show N + 1 - n = N - n + 1 by omega, invFac_step hq]
  · simp [backwardFac, h, show N + 1 - n = 0 by omega]

private def thetaCoeff (q : ℂ) (N n : ℕ) : ℂ :=
  (-q) ^ (n ^ 2) * backwardFac q N n * invFac q (N + n)

private def thetaShift (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => -(q ^ n) * (-q) ^ (n ^ 2)

private lemma thetaShift_mul (q : ℂ) (n : ℕ) :
    q ^ n * thetaShift q n = (-q) ^ (n ^ 2) := by
  cases n with
  | zero => simp [thetaShift]
  | succ n =>
    rw [thetaShift, show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring,
      pow_add (-q), pow_succ (-q) (2 * n), pow_mul (-q) 2 n, neg_sq, pow_succ q n]
    ring

private def thetaFlux (q : ℂ) (N n : ℕ) : ℂ :=
  thetaShift q n * backwardFac q (N + 1) n * invFac q (N + n)

private lemma theta_diff (hq : ‖q‖ < 1) (N n : ℕ) (hn : n ≤ N + 1) :
    (1 - (q ^ (N + 1)) ^ 2) * thetaCoeff q (N + 1) n - thetaCoeff q N n =
      q ^ (N + 1) * (thetaFlux q N n - thetaFlux q N (n + 1)) := by
  have hs : backwardFac q (N + 1) (n + 1) = backwardFac q N n := by
    simp [backwardFac]
  unfold thetaCoeff thetaFlux
  rw [show thetaShift q (n + 1) = -(q ^ n) * (-q) ^ (n ^ 2) from rfl,
    hs, backward_step hq N n, ← invFac_step hq (N + n),
    show N + n + 1 = N + 1 + n by omega, show N + (n + 1) = N + 1 + n by omega,
    ← thetaShift_mul q n, pow_add q (N + 1) n,
    show q ^ (N + 1) = q ^ (N + 1 - n) * q ^ n by rw [← pow_add, Nat.sub_add_cancel hn]]
  ring

private def thetaPoly (q : ℂ) (N : ℕ) : ℂ :=
  2 * ∑ n ∈ range (N + 1), thetaCoeff q N n - invFac q N * invFac q N

private lemma theta_step (hq : ‖q‖ < 1) (N : ℕ) :
    (1 - (q ^ (N + 1)) ^ 2) * thetaPoly q (N + 1) = thetaPoly q N := by
  have hs :
      (1 - (q ^ (N + 1)) ^ 2) * (∑ n ∈ range (N + 2), thetaCoeff q (N + 1) n) -
        (∑ n ∈ range (N + 1), thetaCoeff q N n) =
      q ^ (N + 1) * (invFac q (N + 1) * invFac q N) := by
    have he : ∑ n ∈ range (N + 2), thetaCoeff q N n =
        ∑ n ∈ range (N + 1), thetaCoeff q N n := by
      rw [sum_range_succ]
      simp [thetaCoeff, backwardFac]
    rw [← he, mul_sum, ← sum_sub_distrib]
    calc
      _ = ∑ n ∈ range (N + 2), q ^ (N + 1) * (thetaFlux q N n - thetaFlux q N (n + 1)) :=
        sum_congr rfl fun n hn => theta_diff hq N n (Nat.le_of_lt_succ (mem_range.mp hn))
      _ = _ := by
        rw [← mul_sum, sum_range_sub']
        simp [thetaFlux, thetaShift, backwardFac]
  have hc : (1 - (q ^ (N + 1)) ^ 2) * (invFac q (N + 1) * invFac q (N + 1)) -
      invFac q N * invFac q N = 2 * q ^ (N + 1) * (invFac q (N + 1) * invFac q N) := by
    rw [← invFac_step hq N]
    ring
  unfold thetaPoly
  linear_combination 2 * hs - hc

private lemma theta_finite (hq : ‖q‖ < 1) (N : ℕ) : thetaPoly q N = invFac (q ^ 2) N := by
  induction N with
  | zero => simp [thetaPoly, thetaCoeff, backwardFac, invFac, qPoch]; ring
  | succ N ih =>
    have h := theta_step hq N
    rw [ih, ← pow_mul, Nat.mul_comm (N + 1) 2, pow_mul] at h
    have hne : 1 - (q ^ 2) ^ (N + 1) ≠ 0 := by
      rw [pow_succ' (q ^ 2) N]
      exact factor_ne (sq_lt hq) (sq_lt hq) N
    exact mul_left_cancel₀ hne (h.trans (invFac_step (sq_lt hq) N).symm)

private lemma theta_summable (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-q) ^ (n ^ 2)) := by
  refine (summable_geometric_of_lt_one (norm_nonneg _) hq).of_norm_bounded fun n => ?_
  rw [norm_pow, norm_neg]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow (by decide) n)

private lemma theta_nat (hq : ‖q‖ < 1) :
    thetaPhi (-q) = 2 * (∑' n : ℕ, (-q) ^ (n ^ 2)) - 1 := by
  have hs := theta_summable hq
  have hi : Summable fun n : ℤ => (-q) ^ (n.natAbs ^ 2) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa only [Int.natAbs_natCast] using hs
    · simpa only [Int.natAbs_neg, ← Int.natCast_succ, Int.natAbs_natCast] using
        (summable_nat_add_iff 1).mpr hs
  have h := hi.hasSum.nat_add_neg.tsum_eq
  simp only [Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_zero, zero_pow (by decide : 2 ≠ 0),
    pow_zero, hs.tsum_add hs] at h
  unfold thetaPhi
  linear_combination -h

private lemma theta_limit (hq : ‖q‖ < 1) :
    Tendsto (fun N => ∑' n, thetaCoeff q N n) atTop
      (𝓝 (∑' n : ℕ, (-q) ^ (n ^ 2) * (qpInf q q)⁻¹ * (qpInf q q)⁻¹)) := by
  have hi := invFac_lim hq
  obtain ⟨C, hC⟩ := hi.norm.bddAbove_range
  have hbound (n : ℕ) : ‖invFac q n‖ ≤ C := hC ⟨n, rfl⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  refine tendsto_tsum_of_dominated_convergence
    (((theta_summable hq).norm.mul_right C).mul_right C) (fun n => ?_) (.of_forall ?_)
  · have hback : Tendsto (fun N => backwardFac q N n) atTop (𝓝 (qpInf q q)⁻¹) := by
      refine (hi.comp (tendsto_sub_atTop_nat n)).congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      simp [backwardFac, hN]
    exact (tendsto_const_nhds.mul hback).mul (hi.comp (tendsto_add_atTop_nat n))
  · intro N n
    have hb : ‖backwardFac q N n‖ ≤ C := by
      unfold backwardFac
      split
      · exact hbound _
      · simpa using hC₀
    rw [thetaCoeff, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (hbound _)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC₀)

private lemma theta_quotient (hq : ‖q‖ < 1) :
    thetaPhi (-q) * qpInf (-q) q = qpInf q q := by
  have hi := invFac_lim hq
  have ht := ((tendsto_const_nhds (x := (2 : ℂ))).mul (theta_limit hq)).sub (hi.mul hi)
  have h := tendsto_nhds_unique_of_eventuallyEq ht (invFac_lim (sq_lt hq)) (by
    apply Eventually.of_forall
    intro N
    have hs : ∑' n, thetaCoeff q N n = ∑ n ∈ range (N + 1), thetaCoeff q N n := by
      apply tsum_eq_sum
      intro n hn
      have hlt : ¬n ≤ N := by simp only [mem_range] at hn; omega
      simp [thetaCoeff, backwardFac, hlt]
    dsimp only
    rw [hs]
    exact theta_finite hq N)
  rw [tsum_mul_right, tsum_mul_right, ← qp_sign q hq] at h
  have h' : thetaPhi (-q) * (qpInf q q)⁻¹ * (qpInf q q)⁻¹ =
      (qpInf q q * qpInf (-q) q)⁻¹ := by
    rw [theta_nat hq]
    linear_combination h
  have ha := qp_ne hq hq
  have hb := qp_ne (show ‖-q‖ < 1 by simpa) hq
  field_simp at h'
  exact h'

end

theorem solution(q : ℂ) (hq : ‖q‖ < 1) :
    mockF0 q - 2 * mockPhi0 (-(q ^ 2)) = -(thetaPhi (-q) * rrG q) := by
  let F (k : ℕ) := transformed q q 1 1 k + thetaPhi (-q) * transformed q (-q) 1 1 k
  have hF : HasSum F (mockF0 q + thetaPhi (-q) * rrG q) :=
    (mock_sum hq).add ((rogers_sum hq).mul_left _)
  have parity (k : ℕ) : F k = (1 + (-1) ^ k) * transformed q q 1 1 k := by
    unfold F transformed geomTerm
    rw [← mul_assoc (thetaPhi (-q)), theta_quotient hq, neg_pow q k]
    ring
  have h : HasSum F (2 * mockPhi0 (-(q ^ 2)) + 0) := by
    apply HasSum.even_add_odd
    · refine ((phi_sum (sq_lt hq)).mul_left 2).congr_fun fun k => ?_
      rw [parity, pow_mul (-1 : ℂ) 2 k, neg_one_sq, one_pow, transformed_even hq]
      ring
    · refine hasSum_zero.congr_fun fun k => ?_
      rw [parity, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ) 2 k, neg_one_sq, one_pow]
      ring
  linear_combination hF.unique h
