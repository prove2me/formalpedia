-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.arithmetic_t2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T11:19:07.321964+00:00
-- url     : https://prove2.me/submissions/b4c3a04f-066f-48e5-9d8d-3ee494305bc1

import Definitions.hex_07.hex_ac.Def_RamanujanLostNotebook_PartI_ch18_ch18TriangleCount
import Definitions.hex_22.hex_85.Def_RNotes_PartI_Chapter18_Entry_18_2_4
import Definitions.hex_6b.hex_ad.Def_RNotes_Foundation_CircleCoefficient
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.arithmetic_t2`

Title: Two-triangle divisor formula.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Section 18.2, arithmetic interpretation t2, p. 398, eq. (18.2.3).
Follows from: only in part, from `RNotes.PartI.Chapter18.Entry_18_2_4.entry_18_2_4`. Generating-function form of the same fact: the proved `entry04` (Lambert series psi(q^4)^2 = sum (-1)^n q^(2n)/(1-q^(4n+2)), Chapter18/Statements.lean) gives, after expanding and collecting exponents 2n+k(4n+2)=(2n+1)(2k+1)-1, the coefficient of q^(4m) as the sum over d | 4m+1 of chi_4(d). No rnote theorem states the divisor-count formula for the counting function itself. Confidence
medium-high that this is the right source; it is not a direct bridge.
Difference: rnote proves an identity of tsum power series in q (`psi (q^4)^2 = ∑' n, (-1)^n q^(2n) / (1 - q^(4n+2))` for ‖q‖ < 1); the node is a statement about the integer counting function `ch18TriangleCount 2 n` (ordered pairs of triangular indices summing to n).
Difference: To bridge, one must identify `ch18TriangleCount 2 n` with the n-th coefficient of psi(q)^2 (coefficient extraction / uniqueness of power-series coefficients), expand the Lambert series and regroup it as a sum over divisors of 4n+1, and convert the signed sum into the difference of two counts of divisors congruent to 1 and 3 mod 4. None of this is in rnote.
Difference: The platform definition `ch18TriangleCount` is not vendored under p2m/Definitions, so its exact form was not compared.
-/
namespace RamanujanLostNotebook.PartI

open Complex MeasureTheory Filter Real Metric
open scoped BigOperators Topology Real

noncomputable section

private def t2Tri (j : ℕ) : ℕ := j * (j + 1) / 2

private lemma t2Tri_ge (j : ℕ) : j ≤ t2Tri j := by
  cases j with
  | zero => simp [t2Tri]
  | succ j =>
      change j + 1 ≤ (j + 1) * (j + 1 + 1) / 2
      have h := Nat.mul_le_mul_left (j + 1) (show 2 ≤ j + 1 + 1 by omega)
      omega

private def t2LExp (p : ℕ × ℕ) : ℕ :=
  4 * (t2Tri p.1 + t2Tri p.2)

private def t2RExp (p : ℕ × ℕ) : ℕ :=
  2 * p.1 + (4 * p.1 + 2) * p.2

private def t2Sign (p : ℕ × ℕ) : ℤ := (-1) ^ p.1

private lemma t2LExp_ge (p : ℕ × ℕ) : p.1 + p.2 ≤ t2LExp p := by
  unfold t2LExp
  have h1 := t2Tri_ge p.1
  have h2 := t2Tri_ge p.2
  omega

private lemma t2RExp_ge (p : ℕ × ℕ) : p.1 + p.2 ≤ t2RExp p := by
  unfold t2RExp
  have h := Nat.mul_le_mul_right p.2 (show 1 ≤ 4 * p.1 + 2 by omega)
  rw [one_mul] at h
  omega

private lemma t2Sign_norm (p : ℕ × ℕ) : ‖(t2Sign p : ℂ)‖ ≤ 1 := by
  simp [t2Sign, norm_pow]

private lemma t2_geom_pair (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ × ℕ => r ^ (p.1 + p.2)) := by
  have hs := summable_geometric_of_lt_one hr hr1
  simpa only [pow_add] using
    hs.mul_of_nonneg hs (fun j => pow_nonneg hr j) (fun j => pow_nonneg hr j)

private lemma t2_pair_summable (z : ℂ) (hz : ‖z‖ < 1)
    (a : ℕ × ℕ → ℤ) (e : ℕ × ℕ → ℕ)
    (ha : ∀ p, ‖(a p : ℂ)‖ ≤ 1) (he : ∀ p, p.1 + p.2 ≤ e p) :
    Summable (fun p => (a p : ℂ) * z ^ e p) := by
  apply (t2_geom_pair ‖z‖ (norm_nonneg z) hz).of_norm_bounded
  intro p
  rw [norm_mul, norm_pow]
  calc
    _ ≤ 1 * ‖z‖ ^ e p :=
      mul_le_mul_of_nonneg_right (ha p) (pow_nonneg (norm_nonneg z) _)
    _ = ‖z‖ ^ e p := one_mul _
    _ ≤ _ := pow_le_pow_of_le_one (norm_nonneg z) hz.le (he p)

private lemma t2_psi_pair (z : ℂ) (hz : ‖z‖ < 1) :
    (∑' p : ℕ × ℕ, ((1 : ℤ) : ℂ) * z ^ t2LExp p) =
      RNotes.PartI.Chapter18.psi (z ^ 4) ^ 2 := by
  have hs : Summable (fun j : ℕ => ‖(z ^ 4) ^ t2Tri j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
    intro j
    rw [norm_pow, norm_pow, ← pow_mul]
    apply pow_le_pow_of_le_one (norm_nonneg z) hz.le
    have h := t2Tri_ge j
    omega
  change _ = (∑' j : ℕ, (z ^ 4) ^ t2Tri j) ^ 2
  rw [pow_two, tsum_mul_tsum_of_summable_norm hs hs]
  apply tsum_congr
  intro p
  change ((1 : ℤ) : ℂ) * z ^ (4 * (t2Tri p.1 + t2Tri p.2)) =
    (z ^ 4) ^ t2Tri p.1 * (z ^ 4) ^ t2Tri p.2
  rw [Int.cast_one, one_mul, pow_mul, pow_add]

private lemma t2_lambert_pair (z : ℂ) (hz : ‖z‖ < 1) :
    (∑' p : ℕ × ℕ, (t2Sign p : ℂ) * z ^ t2RExp p) =
      ∑' i : ℕ, ((-1 : ℂ) ^ i * z ^ (2 * i) / (1 - z ^ (4 * i + 2))) := by
  have hs := t2_pair_summable z hz t2Sign t2RExp t2Sign_norm t2RExp_ge
  rw [hs.tsum_prod]
  apply tsum_congr
  intro i
  have hi : ‖z ^ (4 * i + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  calc
    _ = ∑' j : ℕ, (((-1 : ℂ) ^ i * z ^ (2 * i)) * (z ^ (4 * i + 2)) ^ j) := by
      apply tsum_congr
      intro j
      simp only [t2Sign, t2RExp, Prod.fst, Prod.snd, Int.cast_pow, Int.cast_neg,
        Int.cast_one, pow_add, pow_mul]
      ring
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hi] <;> ring

-- The circle coefficient lemma uses integer exponents, including negative ones.
-- On a positive radius the shift by N contributes only a fixed factor.
private lemma t2_shift_major (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (a : ℕ × ℕ → ℤ) (e : ℕ × ℕ → ℕ) (N : ℕ)
    (ha : ∀ p, ‖(a p : ℂ)‖ ≤ 1) (he : ∀ p, p.1 + p.2 ≤ e p) :
    Summable (fun p => ‖(a p : ℂ)‖ * r ^ ((e p : ℤ) - (N : ℤ))) := by
  have hs : Summable (fun p : ℕ × ℕ => r ^ (p.1 + p.2) / r ^ N) :=
    (t2_geom_pair r hr.le hr1).div_const _
  apply hs.of_norm_bounded
  intro p
  rw [zpow_natCast_sub_natCast₀ hr.ne', Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1 * (r ^ e p / r ^ N) :=
      mul_le_mul_of_nonneg_right (ha p) (by positivity)
    _ = r ^ e p / r ^ N := one_mul _
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one hr.le hr1.le (he p)) (pow_nonneg hr.le _)

private lemma t2_shift_sum (z : ℂ) (hz : z ≠ 0)
    (a : ℕ × ℕ → ℤ) (e : ℕ × ℕ → ℕ) (N : ℕ) :
    (∑' p : ℕ × ℕ, ((a p : ℂ) * z ^ ((e p : ℤ) - (N : ℤ)))) =
      (∑' p : ℕ × ℕ, ((a p : ℂ) * z ^ e p)) / z ^ N := by
  calc
    _ = ∑' p : ℕ × ℕ, (((a p : ℂ) * z ^ e p) * (z ^ N)⁻¹) := by
      apply tsum_congr
      intro p
      rw [zpow_natCast_sub_natCast₀ hz, div_eq_mul_inv]
      ring
    _ = _ := by rw [tsum_mul_right, div_eq_mul_inv]

private lemma t2_equal_fibers (n : ℕ) :
    (∑' p : ℕ × ℕ, (if t2LExp p = 4 * n then (1 : ℂ) else 0)) =
      ∑' p : ℕ × ℕ, (if t2RExp p = 4 * n then (t2Sign p : ℂ) else 0) := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  let a : ℕ × ℕ → ℤ := fun _ => 1
  have ha : ∀ p, ‖(a p : ℂ)‖ ≤ 1 := by
    intro p
    simp [a]
  have hL := RNotes.Foundation.CircleCoefficient.circle_coeff_gen
    (fun p => (a p : ℂ)) (fun p => (t2LExp p : ℤ) - ((4 * n : ℕ) : ℤ)) hr
    (t2_shift_major r hr hr1 a t2LExp (4 * n) ha t2LExp_ge)
  have hR := RNotes.Foundation.CircleCoefficient.circle_coeff_gen
    (fun p => (t2Sign p : ℂ)) (fun p => (t2RExp p : ℤ) - ((4 * n : ℕ) : ℤ)) hr
    (t2_shift_major r hr hr1 t2Sign t2RExp (4 * n) t2Sign_norm t2RExp_ge)
  have hi :
      (∮ z in C(0, r), (∑' p : ℕ × ℕ,
        ((a p : ℂ) * z ^ ((t2LExp p : ℤ) - ((4 * n : ℕ) : ℤ)))) * z⁻¹) =
      (∮ z in C(0, r), (∑' p : ℕ × ℕ,
        ((t2Sign p : ℂ) * z ^ ((t2RExp p : ℤ) - ((4 * n : ℕ) : ℤ)))) * z⁻¹) := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hnorm : ‖z‖ = r := by
      simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos hr] using hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      linarith
    have hzd : ‖z‖ < 1 := hnorm.trans_lt hr1
    change
      (∑' p : ℕ × ℕ, ((a p : ℂ) * z ^ ((t2LExp p : ℤ) - ((4 * n : ℕ) : ℤ)))) * z⁻¹ =
      (∑' p : ℕ × ℕ, ((t2Sign p : ℂ) * z ^ ((t2RExp p : ℤ) - ((4 * n : ℕ) : ℤ)))) * z⁻¹
    rw [t2_shift_sum z hz0 a t2LExp (4 * n),
      t2_shift_sum z hz0 t2Sign t2RExp (4 * n)]
    change
      ((∑' p : ℕ × ℕ, ((1 : ℤ) : ℂ) * z ^ t2LExp p) / z ^ (4 * n)) * z⁻¹ =
      ((∑' p : ℕ × ℕ, (t2Sign p : ℂ) * z ^ t2RExp p) / z ^ (4 * n)) * z⁻¹
    rw [t2_psi_pair z hzd, t2_lambert_pair z hzd]
    have h := RNotes.PartI.Chapter18.Entry_18_2_4.entry_18_2_4 z hzd
    change RNotes.PartI.Chapter18.psi (z ^ 4) ^ 2 =
      ∑' i : ℕ, ((-1 : ℂ) ^ i * z ^ (2 * i) / (1 - z ^ (4 * i + 2))) at h
    rw [h]
  rw [hL, hR] at hi
  have hc : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have htest (k : ℕ) : ((k : ℤ) - ((4 * n : ℕ) : ℤ) = 0) ↔ k = 4 * n := by
    omega
  simpa only [a, Int.cast_one, htest] using mul_left_cancel₀ hc hi

private def t2Box (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1)).product (Finset.range (N + 1))

private lemma t2_box_mem (p : ℕ × ℕ) (N : ℕ)
    (h1 : p.1 ≤ N) (h2 : p.2 ≤ N) : p ∈ t2Box N := by
  unfold t2Box
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

private lemma t2_left_fiber (n : ℕ) :
    (ch18TriangleCount 2 n : ℂ) =
      ∑' p : ℕ × ℕ, (if t2LExp p = 4 * n then (1 : ℂ) else 0) := by
  classical
  have hs :
      (∑' p : ℕ × ℕ, (if t2LExp p = 4 * n then (1 : ℂ) else 0)) =
        ∑ p ∈ t2Box n, (if t2LExp p = 4 * n then (1 : ℂ) else 0) := by
    apply tsum_eq_sum
    intro p hp
    have he : t2LExp p ≠ 4 * n := by
      intro h
      have ht : t2Tri p.1 + t2Tri p.2 = n := by
        unfold t2LExp at h
        omega
      have h1 := t2Tri_ge p.1
      have h2 := t2Tri_ge p.2
      exact hp (t2_box_mem p n (by omega) (by omega))
    exact if_neg he
  have hpoly : ch18TriangleCount 2 n =
      ∑ p ∈ t2Box n, (if t2LExp p = 4 * n then (1 : ℤ) else 0) := by
    unfold ch18TriangleCount t2Box
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum, Polynomial.finsetSum_coeff, ← pow_add,
      Polynomial.coeff_X_pow]
    calc
      _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (if t2LExp (i, j) = 4 * n then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        have he : t2LExp (i, j) = 4 * n ↔ n = t2Tri i + t2Tri j := by
          change 4 * (t2Tri i + t2Tri j) = 4 * n ↔ n = t2Tri i + t2Tri j
          omega
        change (if n = t2Tri i + t2Tri j then (1 : ℤ) else 0) =
          (if t2LExp (i, j) = 4 * n then (1 : ℤ) else 0)
        by_cases h : t2LExp (i, j) = 4 * n
        · simp only [if_pos h, if_pos (he.mp h)]
        · simp only [if_neg h, if_neg (fun hn => h (he.mpr hn))]
      _ = _ := (Finset.sum_product (Finset.range (n + 1)) (Finset.range (n + 1))
        (fun p : ℕ × ℕ => if t2LExp p = 4 * n then (1 : ℤ) else 0)).symm
  rw [hpoly, hs, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> norm_num

private lemma t2_product (p : ℕ × ℕ) :
    (2 * p.1 + 1) * (2 * p.2 + 1) = t2RExp p + 1 := by
  unfold t2RExp
  ring

private def t2Chi (d : ℕ) : ℤ :=
  (if d % 4 = 1 then 1 else 0) - (if d % 4 = 3 then 1 else 0)

private lemma t2Sign_chi (p : ℕ × ℕ) : t2Sign p = t2Chi (2 * p.1 + 1) := by
  unfold t2Sign t2Chi
  by_cases h : Even p.1
  · have he : p.1 % 2 = 0 := by
      obtain ⟨k, hk⟩ := h
      omega
    rw [h.neg_one_pow, if_pos (by omega : (2 * p.1 + 1) % 4 = 1),
      if_neg (by omega : (2 * p.1 + 1) % 4 ≠ 3)] <;> norm_num
  · have ho : Odd p.1 := Nat.not_even_iff_odd.mp h
    have he := Nat.odd_iff.mp ho
    rw [ho.neg_one_pow, if_neg (by omega : (2 * p.1 + 1) % 4 ≠ 1),
      if_pos (by omega : (2 * p.1 + 1) % 4 = 3)] <;> norm_num

private def t2RightFiber (n : ℕ) : Finset (ℕ × ℕ) :=
  (t2Box (4 * n)).filter (fun p => t2RExp p = 4 * n)

private lemma t2_right_mem (n : ℕ) (p : ℕ × ℕ) :
    p ∈ t2RightFiber n ↔ t2RExp p = 4 * n := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    have h := t2RExp_ge p
    unfold t2RightFiber
    exact Finset.mem_filter.mpr
      ⟨t2_box_mem p (4 * n) (by omega) (by omega), hp⟩

private lemma t2_right_product (n : ℕ) (p : ℕ × ℕ) (hp : p ∈ t2RightFiber n) :
    (2 * p.1 + 1) * (2 * p.2 + 1) = 4 * n + 1 := by
  rw [t2_product, (t2_right_mem n p).mp hp]

private lemma t2_divisor_bij (n : ℕ) :
    (∑ p ∈ t2RightFiber n, t2Sign p) =
      ∑ d ∈ Nat.divisors (4 * n + 1), t2Chi d := by
  classical
  refine Finset.sum_bij (fun p _ => 2 * p.1 + 1) ?_ ?_ ?_ ?_
  · intro p hp
    exact Nat.mem_divisors.mpr
      ⟨⟨2 * p.2 + 1, (t2_right_product n p hp).symm⟩, by omega⟩
  · intro p hp p' hp' h
    have h1 : p.1 = p'.1 := by omega
    have h2 := t2_right_product n p hp
    have h3 := t2_right_product n p' hp'
    rw [← h1] at h3
    have h4 : (2 * p.1 + 1) * (2 * p.2 + 1) =
        (2 * p.1 + 1) * (2 * p'.2 + 1) := h2.trans h3.symm
    have h5 := mul_left_cancel₀ (show 2 * p.1 + 1 ≠ 0 by omega) h4
    exact Prod.ext h1 (by omega)
  · intro d hd
    obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hd).1
    have ho : Odd (d * k) := by
      rw [← hk]
      exact odd_iff_exists_bit1.mpr ⟨2 * n, by omega⟩
    obtain ⟨i, hi⟩ := odd_iff_exists_bit1.mp (Nat.odd_mul.mp ho).1
    obtain ⟨j, hj⟩ := odd_iff_exists_bit1.mp (Nat.odd_mul.mp ho).2
    have he := t2_product (i, j)
    change (2 * i + 1) * (2 * j + 1) = t2RExp (i, j) + 1 at he
    rw [← hi, ← hj, ← hk] at he
    refine ⟨(i, j), (t2_right_mem n (i, j)).mpr (by omega), ?_⟩
    exact hi.symm
  · intro p hp
    exact t2Sign_chi p

private lemma t2_right_fiber (n : ℕ) :
    (∑' p : ℕ × ℕ, (if t2RExp p = 4 * n then (t2Sign p : ℂ) else 0)) =
      (((∑ d ∈ Nat.divisors (4 * n + 1), if d % 4 = 1 then (1 : ℤ) else 0) -
        (∑ d ∈ Nat.divisors (4 * n + 1), if d % 4 = 3 then (1 : ℤ) else 0) : ℤ) : ℂ) := by
  classical
  have hs :
      (∑' p : ℕ × ℕ, (if t2RExp p = 4 * n then (t2Sign p : ℂ) else 0)) =
        ∑ p ∈ t2RightFiber n, (if t2RExp p = 4 * n then (t2Sign p : ℂ) else 0) := by
    apply tsum_eq_sum
    intro p hp
    exact if_neg (fun h => hp ((t2_right_mem n p).mpr h))
  rw [hs]
  have he :
      (∑ p ∈ t2RightFiber n, (if t2RExp p = 4 * n then (t2Sign p : ℂ) else 0)) =
        ∑ p ∈ t2RightFiber n, (t2Sign p : ℂ) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [if_pos ((t2_right_mem n p).mp hp)]
  rw [he, ← Int.cast_sum, t2_divisor_bij]
  simp only [t2Chi, Finset.sum_sub_distrib]

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Complex MeasureTheory Filter Real Metric
open scoped BigOperators Topology Real
theorem solution (n : ℕ) :
    ch18TriangleCount 2 n =
      (∑ d ∈ Nat.divisors (4 * n + 1), if d % 4 = 1 then (1 : ℤ) else 0) -
      (∑ d ∈ Nat.divisors (4 * n + 1), if d % 4 = 3 then (1 : ℤ) else 0) := by
  have h := t2_equal_fibers n
  rw [← t2_left_fiber n, t2_right_fiber n] at h
  exact_mod_cast h
