-- Prove2me | solution 1 for RamanujanLostNotebook.PartIII.entry_4_2_1
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T06:16:44.161631+00:00
-- url     : https://prove2.me/submissions/bb9f9f4b-78c3-49ef-85fb-aeeaf6a3db1e

import Mathlib
import Definitions.hex_05.hex_fd.Def_RamanujanLostNotebook_PartIII_ch04_ch04DiffTerm
import Definitions.hex_05.hex_ef.Def_RamanujanLostNotebook_PartIII_ch04_ch04Sym
import Definitions.hex_45.hex_16.Def_RamanujanLostNotebook_PartIII_shared_qPochInf

open RamanujanLostNotebook.PartIII

open Filter Topology Finset

private noncomputable def poch (z q : ℂ) (N : ℕ) : ℂ :=
  ∏ k ∈ range N, (1 - z * q ^ k)

private lemma small_mul_pow {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖z * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hz

private lemma factor_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  exact lt_irrefl _ hz

private lemma poch_limit {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto (poch z q) atTop (𝓝 (qPochInf z q)) ∧ qPochInf z q ≠ 0 := by
  have hs : Summable (fun k : ℕ => ‖-(z * q ^ k)‖) := by
    simp only [norm_neg, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
  have hm : Multipliable (fun k : ℕ => 1 - z * q ^ k) := by
    simp only [sub_eq_add_neg]
    exact multipliable_one_add_of_summable hs
  refine ⟨hm.hasProd.tendsto_prod_nat, ?_⟩
  simp only [qPochInf, sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable
    (fun k => by simpa only [sub_eq_add_neg] using factor_ne (small_mul_pow hz hq k)) hs

private lemma euler_ne {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) : poch q q N ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => factor_ne (small_mul_pow hq hq k)

private lemma euler_step (q : ℂ) (N : ℕ) :
    poch q q (N + 1) = poch q q N * (1 - q ^ (N + 1)) := by
  rw [poch, prod_range_succ, pow_succ', poch]

-- The finite partial fractions have a central q-binomial weight, normalized at m = 0.
private noncomputable def central (q : ℂ) (N m : ℕ) : ℂ :=
  if m ≤ N then poch q q N ^ 2 / (poch q q (N - m) * poch q q (N + m)) else 0

private lemma central_spec {q : ℂ} (hq : ‖q‖ < 1) {N m : ℕ} (hm : m ≤ N) :
    central q N m * (poch q q (N - m) * poch q q (N + m)) = poch q q N ^ 2 := by
  rw [central, if_pos hm, div_mul_cancel₀ _ (mul_ne_zero (euler_ne hq _) (euler_ne hq _))]

private lemma central_next_m {q : ℂ} (hq : ‖q‖ < 1) (N m : ℕ) :
    central q N (m + 1) * (1 - q ^ (N + (m + 1))) =
      central q N m * (1 - q ^ (N - m)) := by
  by_cases hm : m < N
  · have h₁ := central_spec hq (show m + 1 ≤ N from hm)
    have h₂ := central_spec hq hm.le
    rw [← Nat.add_assoc, euler_step q (N + m)] at h₁
    have he : poch q q (N - m) = poch q q (N - (m + 1)) * (1 - q ^ (N - m)) := by
      rw [show N - m = N - (m + 1) + 1 by omega, euler_step]
    rw [he] at h₂
    rw [← Nat.add_assoc]
    apply mul_right_cancel₀ (mul_ne_zero (euler_ne hq (N - (m + 1))) (euler_ne hq (N + m)))
    linear_combination h₁ - h₂
  · simp [central, show ¬m + 1 ≤ N by omega, show N - m = 0 by omega]

private lemma central_next_N {q : ℂ} (hq : ‖q‖ < 1) (N m : ℕ) :
    central q (N + 1) m * (1 - q ^ (N + 1 - m)) * (1 - q ^ (N + 1 + m)) =
      central q N m * (1 - q ^ (N + 1)) ^ 2 := by
  by_cases hm : m ≤ N
  · have h := central_spec hq (show m ≤ N + 1 by omega)
    rw [show N + 1 - m = N - m + 1 by omega, show N + 1 + m = N + m + 1 by omega,
      euler_step q (N - m), euler_step q (N + m), euler_step q N] at h
    rw [show N + 1 - m = N - m + 1 by omega, show N + 1 + m = N + m + 1 by omega]
    apply mul_right_cancel₀ (mul_ne_zero (euler_ne hq (N - m)) (euler_ne hq (N + m)))
    linear_combination h - (1 - q ^ (N + 1)) ^ 2 * central_spec hq hm
  · simp [central, hm, show N + 1 - m = 0 by omega]

private noncomputable def weight (q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2)

private lemma triangle_step (m : ℕ) :
    m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
    omega

private lemma weight_step (q : ℂ) (m : ℕ) :
    weight q (m + 1) = -weight q m * q ^ m := by
  rw [weight, weight, Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, triangle_step,
    pow_add q, pow_succ (-1 : ℂ)]
  ring

-- The constant terms in the partial fraction recurrence telescope.
private lemma weight_sum {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) (hN : N ≠ 0) :
    ∑ i ∈ range N, weight q (i + 1) * central q N (i + 1) * (1 + q ^ (i + 1)) = -1 := by
  let F := fun m => weight q m * (central q N m * (1 - q ^ (N + m)))
  have step (m : ℕ) (hm : m ≤ N) :
      weight q m * central q N m * (1 + q ^ m) * (1 - q ^ N) = F m - F (m + 1) := by
    have ht : q ^ (N - m) * q ^ m = q ^ N := by rw [← pow_add, Nat.sub_add_cancel hm]
    dsimp only [F]
    rw [weight_step, central_next_m hq, pow_add q N m, ← ht]
    ring
  have hz : central q N 0 = 1 := by
    simp only [central, Nat.zero_le, if_true, Nat.sub_zero, Nat.add_zero, sq]
    exact div_self (mul_ne_zero (euler_ne hq _) (euler_ne hq _))
  have h₁ : F (0 + 1) = -(1 - q ^ N) := by
    dsimp only [F]
    rw [weight_step, central_next_m hq, hz]
    simp [weight]
  have hlast : F (N + 1) = 0 := by simp [F, central]
  apply mul_right_cancel₀ (factor_ne (show ‖q ^ N‖ < 1 by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hN))
  rw [sum_mul]
  calc
    _ = ∑ i ∈ range N, (F (i + 1) - F (i + 1 + 1)) :=
      sum_congr rfl fun i hi => step (i + 1) (mem_range.mp hi)
    _ = F (0 + 1) - F (N + 1) := sum_range_sub' (fun i => F (i + 1)) N
    _ = _ := by rw [h₁, hlast]; ring

private noncomputable def gap (a : ℂ) : ℂ := a + a⁻¹ - 2

private noncomputable def denom (a t : ℂ) : ℂ := (1 - t) ^ 2 - t * gap a

private lemma denom_factor {a : ℂ} (ha : a ≠ 0) (t : ℂ) :
    denom a t = (1 - a * t) * (1 - a⁻¹ * t) := by
  unfold denom gap
  linear_combination -t ^ 2 * mul_inv_cancel₀ ha

private noncomputable def row (a q : ℂ) (m : ℕ) : ℂ :=
  weight q m * q ^ m *
    ((a - 1) * (1 - a * q ^ m)⁻¹ + (a⁻¹ - 1) * (1 - a⁻¹ * q ^ m)⁻¹)

private lemma small_ratio {z q : ℂ} (hz : ‖z * q‖ < 1) (hq : ‖q‖ < 1) (i : ℕ) :
    ‖z * q ^ (i + 1)‖ < 1 := by
  rw [pow_succ', ← mul_assoc]
  exact small_mul_pow hz hq i

private lemma row_denom {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1)
    (hz : ‖a * q‖ < 1) (hw : ‖a⁻¹ * q‖ < 1) (i : ℕ) :
    row a q (i + 1) * denom a (q ^ (i + 1)) =
      weight q (i + 1) * q ^ (i + 1) * (gap a * (1 + q ^ (i + 1))) := by
  rw [row, mul_assoc, denom_factor ha]
  congr 1
  unfold gap
  linear_combination
    (a - 1) * (1 - a⁻¹ * q ^ (i + 1)) * inv_mul_cancel₀ (factor_ne (small_ratio hz hq i)) +
    (a⁻¹ - 1) * (1 - a * q ^ (i + 1)) * inv_mul_cancel₀ (factor_ne (small_ratio hw hq i)) -
    2 * q ^ (i + 1) * mul_inv_cancel₀ ha

private lemma row_step {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1)
    (hz : ‖a * q‖ < 1) (hw : ‖a⁻¹ * q‖ < 1) (N i : ℕ) (hi : i < N + 1) :
    central q (N + 1) (i + 1) * row a q (i + 1) * denom a (q ^ (N + 1)) =
      central q N (i + 1) * row a q (i + 1) * (1 - q ^ (N + 1)) ^ 2 +
      weight q (i + 1) * central q (N + 1) (i + 1) * (1 + q ^ (i + 1)) *
        (q ^ (N + 1) * gap a) := by
  have ht : q ^ (N + 1 - (i + 1)) * q ^ (i + 1) = q ^ (N + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hd : denom a (q ^ (N + 1)) =
      (1 - q ^ (N + 1 - (i + 1))) * (1 - q ^ (N + 1 + (i + 1))) +
      q ^ (N + 1 - (i + 1)) * denom a (q ^ (i + 1)) := by
    rw [pow_add q (N + 1) (i + 1), ← ht]
    unfold denom
    ring
  rw [hd, mul_add]
  congr 1
  · linear_combination row a q (i + 1) * central_next_N hq N (i + 1)
  · rw [mul_mul_mul_comm, row_denom ha hq hz hw i]
    linear_combination weight q (i + 1) * central q (N + 1) (i + 1) *
      (1 + q ^ (i + 1)) * gap a * ht

private noncomputable def weighted (a q : ℂ) (N : ℕ) : ℂ :=
  ∑' i : ℕ, central q N (i + 1) * row a q (i + 1)

private lemma weighted_eq (a q : ℂ) (N K : ℕ) (h : N ≤ K) :
    weighted a q N = ∑ i ∈ range K, central q N (i + 1) * row a q (i + 1) := by
  apply tsum_eq_sum
  intro i hi
  rw [mem_range] at hi
  simp [central, show ¬i + 1 ≤ N by omega]

private lemma weighted_step {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1)
    (hz : ‖a * q‖ < 1) (hw : ‖a⁻¹ * q‖ < 1) (N : ℕ) :
    (1 - weighted a q (N + 1)) * denom a (q ^ (N + 1)) =
      (1 - weighted a q N) * (1 - q ^ (N + 1)) ^ 2 := by
  rw [sub_mul, one_mul, weighted_eq a q (N + 1) (N + 1) le_rfl, sum_mul,
    sum_congr rfl (fun i hi => row_step ha hq hz hw N i (mem_range.mp hi)),
    sum_add_distrib, ← sum_mul, ← sum_mul, ← weighted_eq a q N (N + 1) (Nat.le_succ _),
    weight_sum hq (N + 1) (Nat.succ_ne_zero _)]
  unfold denom
  ring

private lemma finite_identity {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1)
    (hz : ‖a * q‖ < 1) (hw : ‖a⁻¹ * q‖ < 1) (N : ℕ) :
    (1 - weighted a q N) * (poch (a * q) q N * poch (a⁻¹ * q) q N) = poch q q N ^ 2 := by
  induction N with
  | zero =>
    rw [weighted_eq a q 0 0 le_rfl]
    simp [poch]
  | succ N ih =>
    have hd : poch (a * q) q (N + 1) * poch (a⁻¹ * q) q (N + 1) =
        (poch (a * q) q N * poch (a⁻¹ * q) q N) * denom a (q ^ (N + 1)) := by
      simp only [poch, prod_range_succ, denom_factor ha, pow_succ', mul_assoc]
      ring
    rw [hd, mul_comm _ (denom a _), ← mul_assoc, weighted_step ha hq hz hw,
      mul_right_comm, ih, euler_step, mul_pow]

-- Each of the two geometric series admits a product of geometric majorants.
private noncomputable def geomSide (z q : ℂ) (p : ℕ × ℕ) : ℂ :=
  weight q (p.1 + 1) * q ^ (p.1 + 1) * ((z - 1) * (z * q ^ (p.1 + 1)) ^ p.2)

private lemma split_term (a q : ℂ) (p : ℕ × ℕ) :
    ch04DiffTerm a q p = geomSide a q p + geomSide a⁻¹ q p := by
  unfold ch04DiffTerm geomSide weight ch04Sym
  dsimp only
  rw [triangle_step, pow_add q, pow_add q, pow_mul]
  simp only [mul_pow, pow_succ]
  ring

private lemma summable_side {z q : ℂ} (hz : ‖z * q‖ < 1) (hq : ‖q‖ < 1) :
    Summable (geomSide z q) := by
  have h₁ := summable_geometric_of_lt_one (norm_nonneg _) hq
  have h₂ := (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖z - 1‖
  refine (h₁.mul_of_nonneg h₂ (fun i => by dsimp; positivity)
    (fun n => by dsimp; positivity)).of_norm_bounded ?_
  rintro ⟨i, n⟩
  have hw : ‖weight q (i + 1)‖ ≤ 1 := by
    simp only [weight, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_one₀ (norm_nonneg _) hq.le
  have ht : ‖weight q (i + 1) * q ^ (i + 1)‖ ≤ ‖q‖ ^ i := by
    rw [norm_mul, norm_pow, pow_succ]
    exact (mul_le_of_le_one_left (by positivity) hw).trans
      (mul_le_of_le_one_right (by positivity) hq.le)
  have hr : ‖z * q ^ (i + 1)‖ ≤ ‖z * q‖ := by
    rw [pow_succ', ← mul_assoc, norm_mul (z * q), norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  dsimp only [geomSide]
  rw [norm_mul, norm_mul (z - 1), norm_pow]
  gcongr

private lemma row_sum {a q : ℂ} (hq : ‖q‖ < 1) (hz : ‖a * q‖ < 1) (hw : ‖a⁻¹ * q‖ < 1)
    (i : ℕ) : ∑' n, ch04DiffTerm a q (i, n) = row a q (i + 1) := by
  have h := ((hasSum_geometric_of_norm_lt_one (small_ratio hz hq i)).mul_left (a - 1)).add
    ((hasSum_geometric_of_norm_lt_one (small_ratio hw hq i)).mul_left (a⁻¹ - 1))
  apply HasSum.tsum_eq
  refine (h.mul_left (weight q (i + 1) * q ^ (i + 1))).congr_fun ?_
  intro n
  rw [split_term, mul_add]
  rfl

private lemma weighted_limit {a q : ℂ} (hq : ‖q‖ < 1)
    (hs : Summable (fun i => row a q (i + 1))) :
    Tendsto (weighted a q) atTop (𝓝 (∑' i, row a q (i + 1))) := by
  obtain ⟨hp, hn⟩ := poch_limit hq hq
  have hc (m : ℕ) : Tendsto (fun N => central q N m) atTop (𝓝 1) := by
    have h := (hp.pow 2).div ((hp.comp (tendsto_sub_atTop_nat m)).mul
      (hp.comp (tendsto_add_atTop_nat m))) (mul_ne_zero hn hn)
    rw [sq, div_self (mul_ne_zero hn hn)] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    simp only [central, if_pos hN, Pi.div_apply, Function.comp_apply]
  obtain ⟨C, hC⟩ := (hp.pow 2).norm.bddAbove_range
  obtain ⟨M, hM⟩ := (hp.inv₀ hn).norm.bddAbove_range
  have hC' (n : ℕ) : ‖poch q q n ^ 2‖ ≤ C := hC (Set.mem_range_self n)
  have hM' (n : ℕ) : ‖(poch q q n)⁻¹‖ ≤ M := hM (Set.mem_range_self n)
  have hC₀ := (norm_nonneg _).trans (hC' 0)
  have hM₀ := (norm_nonneg _).trans (hM' 0)
  have bound (N m : ℕ) : ‖central q N m‖ ≤ C * (M * M) := by
    unfold central
    split
    · rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
      gcongr <;> first | apply hC' | apply hM'
    · rw [norm_zero]; positivity
  unfold weighted
  refine tendsto_tsum_of_dominated_convergence (hs.norm.mul_left (C * (M * M))) ?_ ?_
  · intro i
    simpa only [one_mul] using (hc (i + 1)).mul
      (tendsto_const_nhds (x := row a q (i + 1)))
  · exact Eventually.of_forall fun N i => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bound N _) (norm_nonneg _)

theorem solution(a q : ℂ) (hq_a : ‖q‖ < ‖a‖) (hq_inv : ‖q‖ < 1 / ‖a‖) :
    HasSum (ch04DiffTerm a q) (1 - qPochInf q q ^ 2 / (qPochInf (a * q) q * qPochInf (q / a) q)) := by
  have ha₀ := (norm_nonneg q).trans_lt hq_a
  have ha := norm_pos_iff.mp ha₀
  have hz : ‖a * q‖ < 1 := by
    rw [norm_mul, mul_comm]
    exact (lt_div_iff₀ ha₀).mp hq_inv
  have hw : ‖a⁻¹ * q‖ < 1 := by
    rw [← div_eq_inv_mul, norm_div]
    exact (div_lt_one ha₀).mpr hq_a
  have hq : ‖q‖ < 1 := by
    by_contra! h
    rw [norm_mul] at hz
    exact hz.not_ge (one_le_mul_of_one_le_of_one_le (h.trans hq_a.le) h)
  have hs : Summable (ch04DiffTerm a q) :=
    ((summable_side hz hq).add (summable_side hw hq)).congr fun p => (split_term a q p).symm
  have hr := hs.prod
  have he := funext (row_sum hq hz hw)
  rw [he] at hr
  obtain ⟨hp, _⟩ := poch_limit hq hq
  obtain ⟨hzp, hzn⟩ := poch_limit hz hq
  obtain ⟨hwp, hwn⟩ := poch_limit hw hq
  have hlim := ((tendsto_const_nhds (x := (1 : ℂ))).sub (weighted_limit hq hr)).mul (hzp.mul hwp)
  have hid := tendsto_nhds_unique hlim
    ((hp.pow 2).congr (fun N => (finite_identity ha hq hz hw N).symm))
  rw [hs.hasSum_iff, hs.tsum_prod, he, div_eq_inv_mul q a,
    ← (eq_div_iff (mul_ne_zero hzn hwn)).mpr hid, sub_sub_cancel]
