-- Prove2me | solution 1 for SYK.CLT.Rademacher.subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:36.207384+00:00
-- url     : https://prove2.me/submissions/322f9d89-49e7-4a77-b9c1-b80dffc9594f

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Theorems.hex_bf.hex_36.Thm_SYK_CLT_Rademacher_radE_mono
public import Theorems.hex_d5.hex_48.Thm_SYK_CLT_Rademacher_radE_const_mul
public import Theorems.hex_fc.hex_5d.Thm_SYK_CLT_Rademacher_radE_sum
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero


section
public section
open Finset Real
open SYK.GaussianChaos
namespace SYK.CLT.Rademacher
private lemma abs_rad (b : Bool) : |rad b| = 1 := by cases b <;> simp [rad]
private lemma abs_sgnSum_le (N : ℕ) (ε : Fin N → Bool) : |sgnSum N ε| ≤ N := by
  unfold sgnSum
  calc |∑ x, rad (ε x)| ≤ ∑ x, |rad (ε x)| := abs_sum_le_sum_abs _ _
    _ = N := by simp [abs_rad]
private lemma radE_exp (N : ℕ) (θ : ℝ) :
    radE N (fun ε => exp (θ * sgnSum N ε)) = cosh θ ^ N := by
  unfold radE sgnSum
  have : ∀ ε : Fin N → Bool, exp (θ * ∑ x, rad (ε x)) = ∏ x, exp (θ * rad (ε x)) := by
    intro ε; rw [mul_sum, exp_sum]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun (_ : Fin N) b => exp (θ * rad b))]
  simp only [Fintype.univ_bool, rad, mul_ite, mul_one, mul_neg, mem_singleton, Bool.true_eq_false,
    not_false_eq_true, sum_insert, ↓reduceIte, sum_singleton, Bool.false_eq_true, prod_const,
    card_univ, Fintype.card_fin, cosh_eq]
  rw [← inv_pow, ← mul_pow]
  congr 1
  ring
private lemma radE_cosh_le (N : ℕ) (θ : ℝ) :
    radE N (fun ε => cosh (θ * sgnSum N ε)) ≤ exp (θ ^ 2 / 2) ^ N := by
  have h : radE N (fun ε => cosh (θ * sgnSum N ε)) =
      (radE N (fun ε => exp (θ * sgnSum N ε)) +
        radE N (fun ε => exp ((-θ) * sgnSum N ε))) / 2 := by
    unfold radE
    simp only [cosh_eq, ← sum_div, sum_add_distrib, neg_mul]
    ring
  rw [h, radE_exp, radE_exp, cosh_neg]
  have := cosh_le_exp_half_sq θ
  have h0 : 0 ≤ cosh θ := (cosh_pos θ).le
  have := pow_le_pow_left₀ h0 this N
  linarith
private lemma exp_sq_le_sum (M : ℕ) (b : ℝ) (hb : |b| ≤ M) :
    exp (b ^ 2 / 4) ≤ 2 * exp 1 *
      ∑ n ∈ range (M + 2), exp (-(n : ℝ) ^ 2) * cosh (n * b) := by
  set j : ℤ := ⌊b / 2⌋ with hj
  have h1 : (j : ℝ) ≤ b / 2 := Int.floor_le _
  have h1' : b / 2 < j + 1 := Int.lt_floor_add_one _
  have hn : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h2 : b ^ 2 / 4 ≤ 1 + (-(j : ℝ) ^ 2 + b * j) := by nlinarith
  have h3 : exp (b * j) ≤ 2 * cosh ((j.natAbs : ℕ) * b) := by
    have e : cosh (|(j:ℝ)| * b) = cosh (b * j) := by
      rw [← cosh_abs, abs_mul, abs_abs, ← abs_mul, cosh_abs, mul_comm]
    rw [hn, e, cosh_eq]
    have := exp_pos (-(b * j)); linarith
  have h4 : j.natAbs ∈ range (M + 2) := by
    rw [mem_range]
    have hb' := abs_le.mp hb
    have : |(j : ℝ)| < M + 2 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← hn] at this
    exact_mod_cast this
  have h5 := single_le_sum (f := fun n : ℕ => exp (-(n : ℝ) ^ 2) * cosh (n * b))
    (fun n _ => mul_nonneg (exp_pos _).le (cosh_pos _).le) h4
  have hsq : ((j.natAbs : ℕ) : ℝ) ^ 2 = (j : ℝ) ^ 2 := by rw [hn, sq_abs]
  rw [hsq] at h5
  calc exp (b ^ 2 / 4) ≤ exp (1 + (-(j : ℝ) ^ 2 + b * j)) := exp_le_exp.mpr h2
    _ = exp 1 * exp (-(j : ℝ) ^ 2) * exp (b * j) := by rw [exp_add, exp_add]; ring
    _ ≤ exp 1 * exp (-(j : ℝ) ^ 2) * (2 * cosh ((j.natAbs : ℕ) * b)) := by gcongr
    _ = 2 * exp 1 * (exp (-(j : ℝ) ^ 2) * cosh ((j.natAbs : ℕ) * b)) := by ring
    _ ≤ _ := by gcongr
end SYK.CLT.Rademacher
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher
namespace SYK.CLT.Rademacher
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) :
    radE N (fun ε => exp (sgnSum N ε ^ 2 / (4 * N))) ≤
      2 * exp 1 / (1 - exp (-1 / 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : (0 : ℝ) < √N := sqrt_pos.mpr hN'
  have hsN : √(N : ℝ) ≤ N := by
    rw [sqrt_le_left hN'.le]; nlinarith [(by exact_mod_cast hN : (1 : ℝ) ≤ N)]
  have hpt : ∀ ε : Fin N → Bool, exp (sgnSum N ε ^ 2 / (4 * N)) ≤ 2 * exp 1 *
      ∑ n ∈ range (N + 2), exp (-(n : ℝ) ^ 2) * cosh ((n / √N) * sgnSum N ε) := by
    intro ε
    have hb : |sgnSum N ε / √N| ≤ N := by
      rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
      have := abs_sgnSum_le N ε
      have : (N : ℝ) = √N * √N := (mul_self_sqrt hN'.le).symm
      nlinarith
    have := exp_sq_le_sum N _ hb
    have e1 : (sgnSum N ε / √N) ^ 2 / 4 = sgnSum N ε ^ 2 / (4 * N) := by
      rw [div_pow, sq_sqrt hN'.le]; ring
    have e2 : ∀ n : ℕ, (n : ℝ) * (sgnSum N ε / √N) = (n / √N) * sgnSum N ε := by
      intro n; ring
    simpa only [e1, e2] using this
  refine (radE_mono N hpt).trans ?_
  rw [radE_const_mul, radE_sum]
  have hr0 : 0 ≤ exp (-1 / 2) := (exp_pos _).le
  have hr1 : exp (-1 / 2) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have key : ∀ n ∈ range (N + 2), radE N (fun ε => exp (-(n : ℝ) ^ 2) *
      cosh ((n / √N) * sgnSum N ε)) ≤ exp (-1 / 2) ^ n := by
    intro n _
    rw [radE_const_mul]
    refine (mul_le_mul_of_nonneg_left (radE_cosh_le N _) (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    apply exp_le_exp.mpr
    rw [div_pow, sq_sqrt hN'.le]
    field_simp
    have : (n : ℝ) ≤ n ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 2) hr0 hr1
  simp only [Nat.Ico_zero_eq_range, pow_zero] at hg
  have := (sum_le_sum key).trans hg
  have he : 0 < 2 * exp 1 := by positivity
  calc 2 * exp 1 * ∑ n ∈ range (N + 2), radE N (fun ε => exp (-(n : ℝ) ^ 2) *
      cosh ((n / √N) * sgnSum N ε)) ≤ 2 * exp 1 * (1 / (1 - exp (-1 / 2))) := by gcongr
    _ = _ := by ring
end SYK.CLT.Rademacher
