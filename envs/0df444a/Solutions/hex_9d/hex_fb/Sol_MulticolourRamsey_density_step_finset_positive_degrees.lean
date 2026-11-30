-- Prove2me | solution 1 for MulticolourRamsey.density_step_finset_positive_degrees
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:27:49.303037+00:00
-- url     : https://prove2.me/submissions/9045c1f3-1578-4b6f-9adb-ec2ef270579b

import Mathlib
open scoped BigOperators
noncomputable section
open Classical

section -- RamseyGeometryStandalone



/-! Finite weighted form of Lemma 3.2, Balister et al., arXiv:2410.17197v2. -/

open scoped BigOperators

namespace RamseyGeometry

/-- A finite Euclidean Gram kernel, with dimension allowed to vary by colour. -/
def gram {ι X : Type*} {D : ι → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (i : ι) (x y : X) : ℝ :=
  ∑ k, v x i k * v y i k

theorem weighted_gram_product_nonneg {ι X : Type*} [Fintype ι] [Fintype X]
    {D : ι → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ) :
    0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, gram v i x y) := by
  classical
  let a (x : X) (k : ∀ i, D i) : ℝ := w x * (∏ i, v x i (k i))
  have h (x y : X) :
      w x * w y * (∏ i, gram v i x y) = ∑ k : ∀ i, D i, a x k * a y k := by
    simp only [gram, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, a]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  -- Move the coordinate assignment to the outside, then factor the two independent sums.
  calc
    (∑ y, ∑ x, ∑ k : ∀ i, D i, a x k * a y k) =
        ∑ k : ∀ i, D i, ∑ y, ∑ x, a x k * a y k := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X))
        (t := (Finset.univ : Finset (∀ i, D i)))]
    _ = ∑ k : ∀ i, D i, (∑ x, a x k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, mul_comm]
    _ ≥ 0 := Finset.sum_nonneg fun k _ => sq_nonneg _

/-- The product of arbitrary nonnegative integral powers of the paired inner products. -/
theorem weighted_mixed_moment_nonneg {ι X : Type*} [Fintype ι] [Fintype X]
    {D : ι → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ) (m : ι → ℕ) :
    0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, (gram v i x y) ^ m i) := by
  classical
  let v' (x : X) (j : Sigma (fun i => Fin (m i))) (k : D j.1) : ℝ :=
    v x j.1 k
  have hv (x y : X) :
      (∏ j : Sigma (fun i => Fin (m i)), gram v' j x y) =
        ∏ i, (gram v i x y) ^ m i := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i hi
    change (∏ _ : Fin (m i), gram v i x y) = (gram v i x y) ^ m i
    simp
  simpa only [hv] using weighted_gram_product_nonneg v' w

end RamseyGeometry


/-! The scalar kernel in equation (5) and both bounds of Lemma 3.3,
Balister et al., arXiv:2410.17197v2. -/

open scoped BigOperators

namespace RamseyGeometry

/-- The real value of the entire function denoted by `2 + cosh √x` in the paper. -/
noncomputable def kernel (x : ℝ) : ℝ :=
  2 + if 0 ≤ x then Real.cosh (Real.sqrt x) else Real.cos (Real.sqrt (-x))

theorem hasSum_kernel (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / ((2 * n).factorial : ℝ) + if n = 0 then 2 else 0)
      (kernel x) := by
  have hp : HasSum (fun n : ℕ => x ^ n / ((2 * n).factorial : ℝ))
      (if 0 ≤ x then Real.cosh (Real.sqrt x) else Real.cos (Real.sqrt (-x))) := by
    split_ifs with hx
    · convert Real.hasSum_cosh (Real.sqrt x) using 1
      funext n
      rw [pow_mul, Real.sq_sqrt hx]
    · convert Real.hasSum_cos (Real.sqrt (-x)) using 1
      funext n
      rw [pow_mul, Real.sq_sqrt (show 0 ≤ -x by linarith), ← mul_pow]
      simp
  have htwo : HasSum (fun n : ℕ => if n = 0 then (2 : ℝ) else 0) 2 := by
    exact hasSum_ite_eq 0 2
  simpa only [kernel, add_comm] using hp.add htwo

theorem one_le_kernel (x : ℝ) : 1 ≤ kernel x := by
  unfold kernel
  split
  · linarith [Real.one_le_cosh (Real.sqrt x)]
  · linarith [Real.neg_one_le_cos (Real.sqrt (-x))]

theorem kernel_le_three_of_neg {x : ℝ} (hx : x < 0) : kernel x ≤ 3 := by
  simp only [kernel, if_neg (not_le.mpr hx)]
  linarith [Real.cos_le_one (Real.sqrt (-x))]

theorem le_kernel (x : ℝ) : x ≤ kernel x := by
  by_cases hx : 0 ≤ x
  · have hseries := Real.hasSum_cosh (Real.sqrt x)
    have hpartial := hseries.summable.sum_le_tsum (Finset.range 3)
      (fun k _ => by positivity)
    rw [hseries.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ] at hpartial
    norm_num [Real.sq_sqrt hx] at hpartial
    have h₄ : Real.sqrt x ^ 4 = x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hx]
    rw [h₄] at hpartial
    simp only [kernel, if_pos hx]
    nlinarith [sq_nonneg (x - 6)]
  · linarith [one_le_kernel x]

theorem kernel_le_three_mul_exp {x u : ℝ} (hxu : x ≤ u) :
    kernel x ≤ 3 * Real.exp (Real.sqrt u) := by
  have he : 1 ≤ Real.exp (Real.sqrt u) := Real.one_le_exp (Real.sqrt_nonneg _)
  by_cases hx : 0 ≤ x
  · simp only [kernel, if_pos hx, Real.cosh_eq]
    have h₁ := Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hxu)
    have h₂ : Real.exp (-Real.sqrt x) ≤ Real.exp (Real.sqrt u) :=
      Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg u])
    linarith
  · have h₁ := kernel_le_three_of_neg (lt_of_not_ge hx)
    linarith

/-- Equation (5), with the excluded index expressed by `Finset.erase`. -/
noncomputable def testFunction {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  ∑ j, x j * (∏ i ∈ Finset.univ.erase j, kernel (x i))

theorem testFunction_factor {r : ℕ} (x : Fin r → ℝ) :
    testFunction x = (∏ i, kernel (x i)) * (∑ j, x j / kernel (x j)) := by
  classical
  rw [testFunction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.prod_erase_mul _ _ hj]
  field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_kernel (x j)))]

theorem testFunction_le_inside {r : ℕ} (x : Fin r → ℝ)
    (_hx : ∀ i, -(3 * (r : ℝ)) ≤ x i) :
    testFunction x ≤ (3 : ℝ) ^ r * (r : ℝ) *
      Real.exp (∑ i, Real.sqrt (x i + 3 * (r : ℝ))) := by
  have hk : ∀ i : Fin r, 0 ≤ kernel (x i) :=
    fun i => le_trans zero_le_one (one_le_kernel _)
  have hsum : ∑ i, x i / kernel (x i) ≤ (r : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_kernel _))).mpr
          (by simpa using le_kernel (x i))
      _ = _ := by simp
  have hp : (∏ i, kernel (x i)) ≤
      (3 : ℝ) ^ r * Real.exp (∑ i, Real.sqrt (x i + 3 * (r : ℝ))) := by
    have hthree : (∏ _ : Fin r, (3 : ℝ)) = (3 : ℝ) ^ r := by simp
    rw [Real.exp_sum, ← hthree, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => hk i) fun i _ =>
      kernel_le_three_mul_exp (by linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [testFunction_factor]
  calc
    _ ≤ (∏ i, kernel (x i)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (Finset.prod_nonneg fun i _ => hk i)
    _ ≤ _ := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (r : ℝ))

theorem testFunction_le_outside {r : ℕ} (x : Fin r → ℝ) (j : Fin r)
    (hj : x j ≤ -(3 * (r : ℝ))) :
    testFunction x ≤ -1 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from j.pos)
  have hk (i : Fin r) : 0 < kernel (x i) :=
    lt_of_lt_of_le zero_lt_one (one_le_kernel _)
  have hrest : ∑ i ∈ Finset.univ.erase j, x i / kernel (x i) ≤ (r : ℝ) - 1 := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase j, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (div_le_iff₀ (hk i)).mpr (by simpa using le_kernel (x i))
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem
          (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (show 1 ≤ r from j.pos), Nat.cast_one]
  have hj' : x j / kernel (x j) ≤ -(r : ℝ) := by
    apply (div_le_iff₀ (hk j)).mpr
    have hh := kernel_le_three_of_neg (show x j < 0 by linarith)
    have ht := mul_le_mul_of_nonneg_left hh hr.le
    linarith
  have hsum : ∑ i, x i / kernel (x i) ≤ -1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    linarith
  have hp : (1 : ℝ) ≤ ∏ i, kernel (x i) := by
    simpa using Finset.prod_le_prod (f := fun _ : Fin r => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun i _ => one_le_kernel (x i))
  rw [testFunction_factor]
  calc
    _ ≤ (∏ i, kernel (x i)) * (-1) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ -1 := by linarith
end RamseyGeometry


/-! A finite-sum proof of the tail estimate in Lemma 3.1 of Balister et al.,
arXiv:2410.17197v2, p. 8. -/

open scoped BigOperators

namespace RamseyGeometry

/-- A bound on an exponential increment, using the upper endpoint to weight it. -/
theorem exponential_increment_budget {a b c C : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hC : c + 1 ≤ C) :
    Real.exp (-C * b) * (Real.exp (c * b) - Real.exp (c * a)) ≤
      c * (Real.exp (-a) - Real.exp (-b)) := by
  have hstep : 0 ≤ Real.exp (c * b) - Real.exp (c * a) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hc))
  have hexp : Real.exp (-C * b) ≤ Real.exp (-(c + 1) * b) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (ha.trans hab)
  have hb₁ : Real.exp (-(c + 1) * b) * Real.exp (c * b) = Real.exp (-b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hb₂ : Real.exp (-(c + 1) * b) * Real.exp (c * a) =
      Real.exp (-b) * Real.exp (-c * (b - a)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hbd : Real.exp (-b) * Real.exp (b - a) = Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsmall : 1 - Real.exp (-c * (b - a)) ≤ c * (b - a) := by
    linarith [Real.add_one_le_exp (-c * (b - a))]
  have hbig : b - a ≤ Real.exp (b - a) - 1 := by
    linarith [Real.add_one_le_exp (b - a)]
  calc
    _ ≤ Real.exp (-(c + 1) * b) * (Real.exp (c * b) - Real.exp (c * a)) :=
      mul_le_mul_of_nonneg_right hexp hstep
    _ = Real.exp (-b) * (1 - Real.exp (-c * (b - a))) := by
      rw [mul_sub, hb₁, hb₂]
      ring
    _ ≤ Real.exp (-b) * (c * (Real.exp (b - a) - 1)) :=
      mul_le_mul_of_nonneg_left
        (hsmall.trans (mul_le_mul_of_nonneg_left hbig hc)) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm (Real.exp (-b)) c, mul_assoc, mul_sub, hbd, mul_one]

/-- The finite layer estimate. The mass above every nonnegative threshold bounds
the full exponential moment with no continuity or integrability hypotheses. -/
theorem finite_exp_tail_upper {Ω : Type*} (s : Finset Ω) (w z : Ω → ℝ)
    {K c C : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hC : c + 1 ≤ C)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (htail : ∀ u : ℝ, 0 ≤ u →
      (∑ i ∈ s.filter (fun i => u ≤ z i), w i) ≤ K * Real.exp (-C * u)) :
    (∑ i ∈ s, w i * Real.exp (c * z i)) ≤ (∑ i ∈ s, w i) + K * c := by
  classical
  have aux (t : Finset Ω) (hst : t ⊆ s) (a : ℝ) (ha : 0 ≤ a)
      (hat : ∀ i ∈ t, a ≤ z i) :
      (∑ i ∈ t, w i * (Real.exp (c * z i) - Real.exp (c * a))) ≤
        K * c * Real.exp (-a) := by
    induction t using Finset.strongInductionOn generalizing a with
    | _ t ih =>
      by_cases hn : t.Nonempty
      · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image t z hn
        have hab : a ≤ z j := hat j hj
        have hb := ha.trans hab
        have hsub : t ⊆ s.filter (fun i => z j ≤ z i) :=
          fun i hi => Finset.mem_filter.mpr ⟨hst hi, hmin i hi⟩
        have hmass : (∑ i ∈ t, w i) ≤ K * Real.exp (-C * z j) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)).trans (htail (z j) hb)
        have hrest := ih (t.erase j) (Finset.erase_ssubset hj)
          (Finset.erase_subset j t |>.trans hst) (z j) hb
          (fun i hi => hmin i (Finset.mem_of_mem_erase hi))
        have herase :
            (∑ i ∈ t, w i * (Real.exp (c * z i) - Real.exp (c * z j))) =
              ∑ i ∈ t.erase j, w i * (Real.exp (c * z i) - Real.exp (c * z j)) := by
          rw [← Finset.sum_erase_add _ _ hj]
          simp
        have hstep : 0 ≤ Real.exp (c * z j) - Real.exp (c * a) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hc))
        have hcost : (∑ i ∈ t, w i) * (Real.exp (c * z j) - Real.exp (c * a)) ≤
            K * (c * (Real.exp (-a) - Real.exp (-z j))) := by
          refine (mul_le_mul_of_nonneg_right hmass hstep).trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (exponential_increment_budget ha hab hc hC) hK
        calc
          _ = (∑ i ∈ t, w i * (Real.exp (c * z i) - Real.exp (c * z j))) +
              (∑ i ∈ t, w i) * (Real.exp (c * z j) - Real.exp (c * a)) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ _ := by rw [herase]; linarith
      · have ht : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        rw [ht, Finset.sum_empty]
        positivity
  have h := aux s (fun _ h => h) 0 le_rfl hz
  simp only [mul_zero, Real.exp_zero, neg_zero, mul_one, mul_sub, Finset.sum_sub_distrib] at h
  linarith

end RamseyGeometry


/-! The finite-law justification of equation (7) in Balister et al.,
arXiv:2410.17197v2. Truncated products of the power series have nonnegative
expectation by Lemma 3.2, and their limit recovers equation (5). -/

open scoped BigOperators Topology
open Filter

namespace RamseyGeometry

theorem weighted_product_polynomial_nonneg {ι X κ : Type*}
    [Fintype ι] [Fintype X] [Fintype κ]
    (g : ι → X → X → ℝ) (w : X → ℝ) (d : κ → ℕ) (b : ι → κ → ℝ)
    (hb : ∀ i k, 0 ≤ b i k)
    (hm : ∀ m : ι → ℕ, 0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, (g i x y) ^ m i)) :
    0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, ∑ k, b i k * (g i x y) ^ d k) := by
  classical
  have hsum : (∑ x, ∑ y, w x * w y * (∏ i, ∑ k, b i k * (g i x y) ^ d k)) =
      ∑ m : ι → κ, (∏ i, b i (m i)) *
        (∑ x, ∑ y, w x * w y * (∏ i, (g i x y) ^ d (m i))) := by
    simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X))
      (t := (Finset.univ : Finset (ι → κ)))]
    simp only [mul_assoc, mul_left_comm]
  rw [hsum]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hb i (m i)) (hm (fun i => d (m i)))

private noncomputable def kernelCoefficient (n : ℕ) : ℝ :=
  (1 / ((2 * n).factorial : ℝ)) + if n = 0 then 2 else 0

private theorem kernelCoefficient_nonneg (n : ℕ) : 0 ≤ kernelCoefficient n := by
  unfold kernelCoefficient
  split <;> positivity

private theorem coefficient_mul_pow (x : ℝ) (n : ℕ) :
    kernelCoefficient n * x ^ n =
      x ^ n / ((2 * n).factorial : ℝ) + if n = 0 then 2 else 0 := by
  by_cases h : n = 0
  · subst n
    norm_num [kernelCoefficient]
  · simp only [kernelCoefficient, if_neg h, add_zero, div_eq_mul_inv, mul_one, mul_comm]

private noncomputable def partialKernel (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 2), kernelCoefficient k * x ^ k

private theorem tendsto_partialKernel (x : ℝ) :
    Tendsto (fun n => partialKernel n x) atTop (𝓝 (kernel x)) := by
  simpa only [Function.comp_def, partialKernel, coefficient_mul_pow] using
    (hasSum_kernel x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)

/-- Equation (7) uses only nonnegative mixed moments of the input kernels. -/
theorem weighted_testFunction_nonneg {r : ℕ} {X : Type*} [Fintype X]
    (g : Fin r → X → X → ℝ) (w : X → ℝ)
    (hm : ∀ m : Fin r → ℕ, 0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, (g i x y) ^ m i)) :
    0 ≤ ∑ x, ∑ y, w x * w y * RamseyGeometry.testFunction (fun i => g i x y) := by
  classical
  let f (j : Fin r) (n : ℕ) (x y : X) : ℝ :=
    g j x y * (∏ i ∈ Finset.univ.erase j, partialKernel n (g i x y))
  have hfin (j : Fin r) (n : ℕ) :
      0 ≤ ∑ x, ∑ y, w x * w y * f j n x y := by
    let b (i : Fin r) (k : ℕ) : ℝ :=
      if i = j then (if k = 1 then 1 else 0) else kernelCoefficient k
    have hb (i : Fin r) (k : Fin (n + 2)) : 0 ≤ b i k.val := by
      unfold b
      split_ifs <;> first | positivity | exact kernelCoefficient_nonneg _
    have hpoly (x y : X) :
        (∏ i, ∑ k : Fin (n + 2), b i k.val * (g i x y) ^ k.val) = f j n x y := by
      dsimp only [f]
      rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin r))
        (fun i => ∑ k : Fin (n + 2), b i k.val * (g i x y) ^ k.val) (Finset.mem_univ j),
        mul_comm]
      congr 1
      · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => b j k * (g j x y) ^ k) (n + 2)]
        simp [b, ite_mul, Finset.mem_range, show 1 < n + 2 by omega]
      · apply Finset.prod_congr rfl
        intro i hi
        have hne := Finset.ne_of_mem_erase hi
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => b i k * (g i x y) ^ k) (n + 2)]
        simp [b, hne, partialKernel]
    simpa only [hpoly] using
      weighted_product_polynomial_nonneg g w Fin.val (fun i k => b i k.val) hb hm
  have hlim (j : Fin r) :
      Tendsto (fun n => ∑ x, ∑ y, w x * w y * f j n x y) atTop
        (𝓝 (∑ x, ∑ y, w x * w y * (g j x y *
          (∏ i ∈ Finset.univ.erase j, kernel (g i x y))))) := by
    apply tendsto_finsetSum
    intro x hx
    apply tendsto_finsetSum
    intro y hy
    apply Tendsto.const_mul
    apply Tendsto.const_mul
    exact tendsto_finsetProd _ (fun i _ => tendsto_partialKernel (g i x y))
  have hlocal (j : Fin r) := ge_of_tendsto' (hlim j) (hfin j)
  unfold testFunction
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X))
    (t := (Finset.univ : Finset (Fin r)))]
  exact Finset.sum_nonneg fun j _ => hlocal j

end RamseyGeometry


/-! Equations (8)–(9) of Balister et al., arXiv:2410.17197v2.
The tail estimate uses finitely many realised values. -/

open scoped BigOperators

namespace RamseyGeometry

noncomputable def beta (r : ℕ) : ℝ := 1 / (3 : ℝ) ^ (4 * r)
noncomputable def cBoost (r : ℕ) : ℝ := 3 * (r : ℝ) * Real.sqrt r
noncomputable def reservoirExponent (r : ℕ) : ℝ := 4 * (r : ℝ) * Real.sqrt r

private theorem constants_budget (r : ℕ) (hr : 0 < r) :
    beta r < 1 / 2 ∧
      (3 : ℝ) ^ r * (r : ℝ) * (beta r + (beta r * (r : ℝ)) * cBoost r) ≤ 1 / 2 := by
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have hr₂ : Real.sqrt (r : ℝ) ≤ r := (Real.sqrt_le_iff).mpr
    ⟨by positivity, by nlinarith⟩
  have hc : cBoost r ≤ 3 * (r : ℝ) ^ 2 := by
    unfold cBoost
    nlinarith [mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ 3 * (r : ℝ) by positivity)]
  have hbeta : 0 < beta r := by unfold beta; positivity
  have hp : (0 : ℝ) < 3 ^ (4 * r) := by positivity
  have hb : (3 : ℝ) ^ 4 ≤ 3 ^ (4 * r) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · unfold beta
    apply (div_lt_iff₀ hp).mpr
    norm_num at hb
    linarith
  · have hmono := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ beta r * (r : ℝ) from mul_nonneg hbeta.le (by positivity))
    have hsum : beta r + (beta r * (r : ℝ)) * cBoost r ≤
        beta r + (beta r * (r : ℝ)) * (3 * (r : ℝ) ^ 2) := by linarith
    refine (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (3 : ℝ) ^ r * (r : ℝ) by positivity)).trans ?_
    unfold beta
    have hpow : (3 : ℝ) ^ (4 * r) = 3 ^ r * 3 ^ (3 * r) := by
      rw [← pow_add]
      congr 1
      omega
    have hquot :
        (3 : ℝ) ^ r * (r : ℝ) *
            (1 / (3 : ℝ) ^ (4 * r) + (1 / (3 : ℝ) ^ (4 * r) * (r : ℝ)) *
              (3 * (r : ℝ) ^ 2)) =
          ((r : ℝ) + 3 * (r : ℝ) ^ 4) / (3 : ℝ) ^ (3 * r) := by
      rw [hpow]
      field_simp
    rw [hquot]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ (3 * r))).mpr
    by_cases h : r = 1
    · subst r; norm_num
    · have hr' : 2 ≤ r := by omega
      have hsquares (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ n := by
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases hh : n = 1
          · subst n; norm_num
          · have hnn : 2 ≤ n := by omega
            have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hnn
            rw [Nat.cast_succ, pow_succ (3 : ℝ) n]
            nlinarith [ih hnn, sq_nonneg ((n : ℝ) - 2)]
      have h₄ : (r : ℝ) ^ 4 ≤ (3 : ℝ) ^ (2 * r) := by
        calc
          _ = ((r : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ ((3 : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) (hsquares r hr') 2
          _ = _ := by rw [← pow_mul, Nat.mul_comm r 2]
      have hpow2 : (3 : ℝ) ^ (3 * r) = 3 ^ r * 3 ^ (2 * r) := by
        rw [← pow_add]
        congr 1
        omega
      have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        have hh := pow_le_pow_right₀ hr₁ (show 1 ≤ 4 by decide)
        simpa only [pow_one] using hh
      have h9 : (9 : ℝ) ≤ 3 ^ r := by
        have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hr'
        norm_num at hh
        exact hh
      rw [hpow2]
      nlinarith [mul_le_mul_of_nonneg_right h9 (show (0 : ℝ) ≤ 3 ^ (2 * r) by positivity)]

/-- The colour-selection part of Lemma 3.1 for an arbitrary finite law
whose expectation of the test function at the prescribed scale is nonnegative. -/
theorem selection_of_nonneg_test {Ω : Type*} [Fintype Ω] {r : ℕ} (hr : 0 < r)
    (g : Ω → Fin r → ℝ) (w : Ω → ℝ) (hw : ∀ p, 0 ≤ w p) (hmass : ∑ p, w p = 1)
    (hE : 0 ≤ ∑ p, w p * testFunction (fun i => 3 * (r : ℝ) * g p i)) :
    ∃ lam : ℝ, -1 ≤ lam ∧ ∃ j : Fin r,
      beta r * Real.exp (-(reservoirExponent r) * Real.sqrt (lam + 1)) ≤
        ∑ p ∈ Finset.univ.filter (fun p => (∀ i, -1 ≤ g p i) ∧ lam ≤ g p j), w p := by
  classical
  let R : ℝ := r
  let j₀ : Fin r := ⟨0, hr⟩
  let G (p : Ω) : Prop := ∀ i, -1 ≤ g p i
  let s := Finset.univ.filter G
  let c := cBoost r
  let C := reservoirExponent r
  let M (p : Ω) : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ (g p)
  let z (p : Ω) : ℝ := Real.sqrt (M p + 1)
  have hR : 1 ≤ R := by
    change (1 : ℝ) ≤ (r : ℝ)
    exact_mod_cast (show 1 ≤ r from hr)
  have hR0 : 0 ≤ R := by linarith
  have hsR : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  have hc : 0 ≤ c := by unfold c cBoost; positivity
  have hC : c + 1 ≤ C := by
    dsimp [c, C, cBoost, reservoirExponent]
    change 3 * R * Real.sqrt R + 1 ≤ 4 * R * Real.sqrt R
    nlinarith [mul_le_mul_of_nonneg_left hsR hR0]
  have hβ : 0 ≤ beta r := by unfold beta; positivity
  have hM (p : Ω) (j : Fin r) : g p j ≤ M p :=
    Finset.le_sup' (g p) (Finset.mem_univ j)
  have hMp (p : Ω) (hp : p ∈ s) : 0 ≤ M p + 1 := by
    have hp' := (Finset.mem_filter.mp hp).2 j₀
    linarith [hM p j₀]
  by_contra! hn
  have htail (u : ℝ) (hu : 0 ≤ u) :
      (∑ p ∈ s.filter (fun p => u ≤ z p), w p) ≤
        (beta r * R) * Real.exp (-C * u) := by
    let q (j : Fin r) (p : Ω) : Prop := G p ∧ u ^ 2 - 1 ≤ g p j
    have hpoint (p : Ω) :
        (if p ∈ s ∧ u ≤ z p then w p else 0) ≤ ∑ j, if q j p then w p else 0 := by
      split_ifs with hp
      · have hle := (Real.le_sqrt hu (hMp p hp.1)).mp hp.2
        have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
        obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r)) (g p) hne
        have hmle : M p ≤ g p j := Finset.sup'_le hne (g p) hj
        have hq : q j p := ⟨(Finset.mem_filter.mp hp.1).2, by linarith⟩
        calc
          _ = (if q j p then w p else 0) := by rw [if_pos hq]
          _ ≤ _ := Finset.single_le_sum (f := fun i : Fin r => if q i p then w p else 0)
            (fun i _ => by split <;> first | exact hw p | exact le_rfl)
            (Finset.mem_univ j)
      · exact Finset.sum_nonneg fun i _ => by split <;> first | exact hw p | exact le_rfl
    have hsingle (j : Fin r) :
        (∑ p ∈ Finset.univ.filter (q j), w p) ≤ beta r * Real.exp (-C * u) := by
      have hh := hn (u ^ 2 - 1) (by nlinarith [sq_nonneg u]) j
      change (∑ p ∈ Finset.univ.filter (q j), w p) <
        beta r * Real.exp (-C * Real.sqrt (u ^ 2 - 1 + 1)) at hh
      rw [sub_add_cancel, Real.sqrt_sq hu] at hh
      exact hh.le
    calc
      _ = ∑ p, if p ∈ s ∧ u ≤ z p then w p else 0 := by
        change (∑ p ∈ (Finset.univ.filter G).filter (fun p => u ≤ z p), w p) = _
        rw [Finset.filter_filter, Finset.sum_filter]
        simp [s]
      _ ≤ ∑ p, ∑ j, if q j p then w p else 0 := Finset.sum_le_sum fun p _ => hpoint p
      _ = ∑ j, ∑ p ∈ Finset.univ.filter (q j), w p := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _j : Fin r, beta r * Real.exp (-C * u) :=
        Finset.sum_le_sum fun j _ => hsingle j
      _ = _ := by simp [R]; ring
  have hsmall : (∑ p ∈ s, w p) ≤ beta r := by
    have hh := hn (-1) (by norm_num) j₀
    have heq : Finset.univ.filter (fun p => (∀ i, -1 ≤ g p i) ∧ -1 ≤ g p j₀) = s := by
      ext p
      simp only [s, G, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, h j₀⟩⟩
    rw [heq] at hh
    norm_num at hh
    exact hh.le
  have hmoment := finite_exp_tail_upper s w z (K := beta r * R)
    (mul_nonneg hβ hR0) hc hC (fun p _ => hw p) (fun _ _ => Real.sqrt_nonneg _) htail
  have hmoment' : (∑ p ∈ s, w p * Real.exp (c * z p)) ≤ beta r + (beta r * R) * c :=
    hmoment.trans (add_le_add_left hsmall _)
  let F (p : Ω) : ℝ := testFunction (fun i => 3 * R * g p i)
  have hin (p : Ω) (hp : G p) :
      F p ≤ (3 : ℝ) ^ r * R * Real.exp (c * z p) := by
    have hlow (i : Fin r) : -(3 * R) ≤ 3 * R * g p i := by
      have hh := mul_le_mul_of_nonneg_left (hp i) (show 0 ≤ 3 * R by positivity)
      linarith
    refine (testFunction_le_inside (fun i => 3 * R * g p i) hlow).trans ?_
    change (3 : ℝ) ^ r * R * Real.exp (∑ i, Real.sqrt (3 * R * g p i + 3 * R)) ≤ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hs3 : Real.sqrt (3 * R) ≤ 3 * Real.sqrt R := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      norm_num [Real.sqrt_le_iff]
    calc
      _ ≤ ∑ _i : Fin r, 3 * Real.sqrt R * z p := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ Real.sqrt (3 * R * (M p + 1)) := by
            apply Real.sqrt_le_sqrt
            have hh := mul_le_mul_of_nonneg_left (hM p i) (show 0 ≤ 3 * R by positivity)
            nlinarith
          _ = Real.sqrt (3 * R) * z p := Real.sqrt_mul (by positivity) _
          _ ≤ _ := mul_le_mul_of_nonneg_right hs3 (Real.sqrt_nonneg _)
      _ = _ := by simp [R, c, cBoost]; ring
  have hout (p : Ω) (hp : ¬ G p) : F p ≤ -1 := by
    obtain ⟨i, hi⟩ := not_forall.mp hp
    apply testFunction_le_outside (fun i => 3 * R * g p i) i
    have hh := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hi))
      (show 0 ≤ 3 * R by positivity)
    linarith
  let s' : Finset Ω := Finset.univ.filter (fun p => ¬ G p)
  have hsumMass : (∑ p ∈ s, w p) + ∑ p ∈ s', w p = 1 := by
    rw [show (∑ p ∈ s, w p) + ∑ p ∈ s', w p = ∑ p, w p from
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω) G w, hmass]
  have hsplit : 0 ≤ (∑ p ∈ s, w p * F p) + ∑ p ∈ s', w p * F p := by
    rw [show (∑ p ∈ s, w p * F p) + ∑ p ∈ s', w p * F p = ∑ p, w p * F p from
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω) G (fun p => w p * F p)]
    exact hE
  have hgood : (∑ p ∈ s, w p * F p) ≤ (3 : ℝ) ^ r * R *
      (beta r + (beta r * R) * c) := by
    have hbound := mul_le_mul_of_nonneg_left hmoment'
      (show 0 ≤ (3 : ℝ) ^ r * R by positivity)
    refine le_trans ?_ hbound
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hin p (Finset.mem_filter.mp hp).2) (hw p)
  have hbad : (∑ p ∈ s', w p * F p) ≤ -(∑ p ∈ s', w p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    simpa using mul_le_mul_of_nonneg_left (hout p (Finset.mem_filter.mp hp).2) (hw p)
  obtain ⟨h₁, h₂⟩ := constants_budget r hr
  change (3 : ℝ) ^ r * R * (beta r + (beta r * R) * c) ≤ 1 / 2 at h₂
  linarith

end RamseyGeometry


/-! Lemma 3.1 of Balister et al., arXiv:2410.17197v2, for the finite product
law of two independent draws with the same distribution. The Euclidean
coordinate type may vary by colour. -/

open scoped BigOperators

namespace RamseyGeometry

set_option maxHeartbeats 1200000 in
/-- The weighted finite-law form of the paper's geometric lemma. -/
theorem geometric_lemma {r : ℕ} (hr : 0 < r) {X : Type*} [Fintype X]
    {D : Fin r → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) :
    ∃ lam : ℝ, -1 ≤ lam ∧ ∃ j : Fin r,
      beta r * Real.exp (-(reservoirExponent r) * Real.sqrt (lam + 1)) ≤
        ∑ p ∈ Finset.univ.filter
          (fun p : X × X => (∀ i, -1 ≤ gram v i p.1 p.2) ∧ lam ≤ gram v j p.1 p.2),
          w p.1 * w p.2 := by
  classical
  have hmass' : ∑ p : X × X, w p.1 * w p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner (x : X) : (∑ y, w x * w y) = w x := by
      rw [← Finset.mul_sum, hmass, mul_one]
    simp_rw [hinner]
    exact hmass
  let v' (x : X) (i : Fin r) (k : D i) : ℝ := Real.sqrt (3 * (r : ℝ)) * v x i k
  have hscale (i : Fin r) (x y : X) :
      gram v' i x y = 3 * (r : ℝ) * gram v i x y := by
    rw [gram, gram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Real.sqrt (3 * (r : ℝ)) * v x i k) *
        (Real.sqrt (3 * (r : ℝ)) * v y i k) = _
    calc
      _ = (Real.sqrt (3 * (r : ℝ))) ^ 2 * (v x i k * v y i k) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  have hE :
      0 ≤ ∑ p : X × X, w p.1 * w p.2 *
        testFunction (fun i => 3 * (r : ℝ) * gram v i p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    simpa only [hscale] using weighted_testFunction_nonneg (gram v') w
      (weighted_mixed_moment_nonneg v' w)
  exact selection_of_nonneg_test (Ω := X × X) hr (fun p i => gram v i p.1 p.2)
    (fun p => w p.1 * w p.2) (fun p => mul_nonneg (hw p.1) (hw p.2)) hmass' hE

end RamseyGeometry


/-! The exact event of Lemma 3.1, expressed with finite product-law weights. -/

open scoped BigOperators

namespace MulticolourRamsey

/-- Balister et al., arXiv:2410.17197v2, Lemma 3.1. -/
theorem geometric_lemma_3_1 (r : ℕ) (hr : 0 < r) {X : Type*} [Fintype X]
    {D : Fin r → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) :
    ∃ threshold : ℝ, -1 ≤ threshold ∧ ∃ i : Fin r,
      (1 / (3 : ℝ) ^ (4 * r)) * Real.exp (-(4 * (r : ℝ) * Real.sqrt r) *
        Real.sqrt (threshold + 1)) ≤
        ∑ p ∈ Finset.univ.filter
          (fun p : X × X => threshold ≤ (∑ k, v p.1 i k * v p.2 i k) ∧
            ∀ j ≠ i, -1 ≤ (∑ k, v p.1 j k * v p.2 j k)),
          w p.1 * w p.2 := by
  classical
  obtain ⟨threshold, ht, i, hi⟩ := RamseyGeometry.geometric_lemma hr v w hw hmass
  refine ⟨threshold, ht, i, ?_⟩
  have heq :
      Finset.univ.filter (fun p : X × X =>
        (∀ j, -1 ≤ RamseyGeometry.gram v j p.1 p.2) ∧
          threshold ≤ RamseyGeometry.gram v i p.1 p.2) =
      Finset.univ.filter (fun p : X × X =>
        threshold ≤ (∑ k, v p.1 i k * v p.2 i k) ∧
          ∀ j ≠ i, -1 ≤ (∑ k, v p.1 j k * v p.2 j k)) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨_, h⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, h.2, fun j _ => h.1 j⟩
    · intro hp
      obtain ⟨_, h⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ p, (fun j => ?_), h.1⟩
      by_cases he : j = i
      · subst j
        exact ht.trans h.1
      · exact h.2 j he
  rw [heq] at hi
  simpa only [RamseyGeometry.beta, RamseyGeometry.reservoirExponent] using hi

end MulticolourRamsey

end

section -- RamseyGeometryUniform


/-! A uniform finite fibre estimate for the passage from Lemma 3.1 to
Lemma 2.2 of Balister et al., arXiv:2410.17197v2, p. 9. -/

open scoped BigOperators

namespace RamseyGeometry

theorem exists_large_uniform_fibre {X : Type*} [Fintype X] [Nonempty X]
    (P : X → X → Prop) [∀ x y, Decidable (P x y)] (δ : ℝ)
    (h : δ ≤ ∑ p ∈ Finset.univ.filter (fun p : X × X => P p.1 p.2),
        (1 / (Fintype.card X : ℝ)) * (1 / (Fintype.card X : ℝ))) :
    ∃ x : X, δ * (Fintype.card X : ℝ) ≤
      ((Finset.univ.filter (P x)).card : ℝ) := by
  classical
  let N : ℝ := Fintype.card X
  have hN : 0 < N := by
    change (0 : ℝ) < Fintype.card X
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  let k (x : X) : ℝ := (Finset.univ.filter (P x)).card
  have hcount (x : X) : (∑ y, if P x y then (1 : ℝ) else 0) = k x := by
    rw [← Finset.sum_filter]
    simp [k]
  have hp : (∑ p ∈ Finset.univ.filter (fun p : X × X => P p.1 p.2),
      (1 / N) * (1 / N)) = (∑ x, k x) / (N * N) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hcount, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [one_div, mul_inv_rev]
  change δ ≤ (∑ p ∈ Finset.univ.filter (fun p : X × X => P p.1 p.2), (1 / N) * (1 / N)) at h
  rw [hp, le_div_iff₀ (mul_pos hN hN)] at h
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset X) k Finset.univ_nonempty
  refine ⟨x, ?_⟩
  have hmax : (∑ y, k y) ≤ N * k x := by
    calc
      _ ≤ ∑ _y : X, k x := Finset.sum_le_sum hx
      _ = _ := by simp [N, nsmul_eq_mul]
  have hm : N * (δ * N) ≤ N * k x := by
    have hh := h.trans hmax
    nlinarith
  exact le_of_mul_le_mul_left hm hN

end RamseyGeometry

end

section -- RamseyGeometryUniformBridge


open scoped BigOperators

namespace RamseyGeometry

/-- Fix the first uniform draw as needed in the proof of Lemma 2.2. -/
theorem exists_geometric_fibre {r : ℕ} (hr : 0 < r) {X : Type*} [Fintype X] [Nonempty X]
    {D : Fin r → Type*} [∀ i, Fintype (D i)] (v : X → ∀ i, D i → ℝ) :
    ∃ threshold : ℝ, -1 ≤ threshold ∧ ∃ i : Fin r, ∃ x : X,
      (1 / (3 : ℝ) ^ (4 * r)) * Real.exp (-(4 * (r : ℝ) * Real.sqrt r) *
        Real.sqrt (threshold + 1)) * (Fintype.card X : ℝ) ≤
        ((Finset.univ.filter (fun y : X =>
          threshold ≤ (∑ k, v x i k * v y i k) ∧
            ∀ j ≠ i, -1 ≤ (∑ k, v x j k * v y j k))).card : ℝ) := by
  classical
  let w : ℝ := 1 / (Fintype.card X : ℝ)
  have hN : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hm : (∑ _x : X, w) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    dsimp [w]
    field_simp
  obtain ⟨threshold, hthreshold, i, hi⟩ :=
    MulticolourRamsey.geometric_lemma_3_1 r hr v (fun _ => w) (fun _ => hw) hm
  let P (x y : X) : Prop :=
    threshold ≤ (∑ k, v x i k * v y i k) ∧
      ∀ j ≠ i, -1 ≤ (∑ k, v x j k * v y j k)
  obtain ⟨x, hx⟩ := exists_large_uniform_fibre P _ hi
  exact ⟨threshold, hthreshold, i, x, hx⟩

end RamseyGeometry

end

section -- RamseyGeometryOverlap


/-! The normalization identity used to deduce Lemma 2.2 from Lemma 3.1 in
Balister et al., arXiv:2410.17197v2, p. 9. -/

open scoped BigOperators

namespace RamseyGeometry

noncomputable def centeredIndicator {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (d : ℕ) (α : ℝ) (k : A) : ℝ :=
  ((if k ∈ S then 1 else 0) - ((d : ℝ) / Fintype.card A)) /
    Real.sqrt (α * (d : ℝ))

/-- Real division at zero makes the normalization the zero vector when d = 0. -/
theorem centered_overlap {A : Type*} [Fintype A] [DecidableEq A]
    (S T : Finset A) (d : ℕ) (α : ℝ) (hα : 0 < α)
    (hS : S.card = d) (hT : T.card = d) :
    (∑ k, centeredIndicator S d α k * centeredIndicator T d α k) =
      (((S ∩ T).card : ℝ) / d - ((d : ℝ) / Fintype.card A)) / α := by
  by_cases hd : d = 0
  · simp [hd, centeredIndicator]
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hN : (0 : ℝ) < Fintype.card A := by
    have hle := Finset.card_le_univ S
    rw [hS] at hle
    exact hd'.trans_le (by exact_mod_cast hle)
  let p : ℝ := (d : ℝ) / Fintype.card A
  let a (k : A) : ℝ := if k ∈ S then 1 else 0
  let b (k : A) : ℝ := if k ∈ T then 1 else 0
  have hcount (U : Finset A) : (∑ k : A, if k ∈ U then (1 : ℝ) else 0) = U.card := by
    rw [← Finset.sum_filter]
    have hU : (Finset.univ.filter (fun k : A => k ∈ U)) = U := by ext k; simp
    simp [hU]
  have ha : ∑ k, a k = (d : ℝ) := by simpa [a, hS] using hcount S
  have hb : ∑ k, b k = (d : ℝ) := by simpa [b, hT] using hcount T
  have hab : ∑ k, a k * b k = ((S ∩ T).card : ℝ) := by
    rw [← hcount (S ∩ T)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hkS : k ∈ S <;> by_cases hkT : k ∈ T <;>
      simp [a, b, Finset.mem_inter, hkS, hkT]
  have hp : (Fintype.card A : ℝ) * p = d := by
    dsimp [p]
    field_simp
  have hnum :
      ∑ k, (a k - p) * (b k - p) = ((S ∩ T).card : ℝ) - p * (d : ℝ) := by
    calc
      _ = ∑ k, (a k * b k - p * a k - p * b k + p * p) :=
        Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ha, hb, hab, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        nlinarith [congrArg (fun q : ℝ => q * p) hp]
  change (∑ k, (a k - p) / Real.sqrt (α * (d : ℝ)) *
      ((b k - p) / Real.sqrt (α * (d : ℝ)))) = (((S ∩ T).card : ℝ) / d - p) / α
  calc
    _ = (∑ k, (a k - p) * (b k - p)) / (α * (d : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt (mul_nonneg hα.le hd'.le)]
    _ = _ := by
      rw [hnum]
      field_simp

end RamseyGeometry

end

section -- RamseyDensityStep


/-! Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and
Tiba, “Upper bounds for multicolour Ramsey numbers,” arXiv:2410.17197v2,
Lemma 2.2 (pp. 4 and 9). We give the positive-degree finset version needed
in Theorem 2.1, with an arbitrary prescribed lower degree in each colour. -/

open scoped BigOperators

namespace MulticolourRamsey

/-- A common fibre of the centred neighbourhood vectors retains every colour
within its tolerance, with a selected colour satisfying the stronger bound. -/
theorem density_step_lemma_2_2 {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (X : Finset V) (hX : X.Nonempty) (Y : Fin r → Finset V)
    (N : Fin r → V → Finset V) (d : Fin r → ℕ) (α : Fin r → ℝ)
    (hd : ∀ j, 0 < d j) (hα : ∀ j, 0 < α j)
    (hdeg : ∀ x ∈ X, ∀ j, d j ≤ (N j x ∩ Y j).card) :
    ∃ (x : V) (i : Fin r) (threshold : ℝ) (X' : Finset V) (Y' : Fin r → Finset V),
      x ∈ X ∧ -1 ≤ threshold ∧ X' ⊆ X ∧
      (1 / (3 : ℝ) ^ (4 * r)) * Real.exp (-(4 * (r : ℝ) * Real.sqrt r) *
        Real.sqrt (threshold + 1)) * (X.card : ℝ) ≤ (X'.card : ℝ) ∧
      (∀ j, Y' j ⊆ N j x ∩ Y j ∧ (Y' j).card = d j) ∧
      (∀ y ∈ X', (d i : ℝ) / (Y i).card + threshold * α i ≤
        ((N i y ∩ Y' i).card : ℝ) / d i) ∧
      (∀ y ∈ X', ∀ j, (d j : ℝ) / (Y j).card - α j ≤
        ((N j y ∩ Y' j).card : ℝ) / d j) := by
  classical
  let _ : Nonempty X := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨⟨x, hx⟩⟩
  have htrim (x : X) (j : Fin r) :
      ∃ T : Finset V, T ⊆ N j x ∩ Y j ∧ T.card = d j :=
    Finset.exists_subset_card_eq (hdeg x x.property j)
  choose T hT hTd using htrim
  let S (x : X) (j : Fin r) : Finset (Y j) := (T x j).subtype (· ∈ Y j)
  have hmap (x : X) (j : Fin r) :
      (S x j).map (Function.Embedding.subtype (· ∈ Y j)) = T x j :=
    Finset.subtype_map_of_mem (fun u hu => (Finset.mem_inter.mp (hT x j hu)).2)
  have hSd (x : X) (j : Fin r) : (S x j).card = d j := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Y j)), hmap, hTd]
  let v (x : X) (j : Fin r) : Y j → ℝ :=
    RamseyGeometry.centeredIndicator (S x j) (d j) (α j)
  have hv (x y : X) (j : Fin r) :
      (∑ k, v x j k * v y j k) =
        (((T x j ∩ T y j).card : ℝ) / d j - ((d j : ℝ) / (Y j).card)) / α j := by
    have hcard : (S x j ∩ S y j).card = (T x j ∩ T y j).card := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Y j)),
        Finset.map_inter, hmap, hmap]
    simpa only [v, hcard, Fintype.card_coe] using
      RamseyGeometry.centered_overlap (S x j) (S y j) (d j) (α j)
        (hα j) (hSd x j) (hSd y j)
  obtain ⟨threshold, hthreshold, i, x, hx⟩ := RamseyGeometry.exists_geometric_fibre hr v
  let P (y : X) : Prop :=
    threshold ≤ (∑ k, v x i k * v y i k) ∧
      ∀ j ≠ i, -1 ≤ (∑ k, v x j k * v y j k)
  let F : Finset X := Finset.univ.filter P
  let X' : Finset V := F.map (Function.Embedding.subtype (· ∈ X))
  have hbound (y : X) (j : Fin r) (t : ℝ)
      (ht : t ≤ (∑ k, v x j k * v y j k)) :
      (d j : ℝ) / (Y j).card + t * α j ≤ ((N j y ∩ T x j).card : ℝ) / d j := by
    rw [hv, le_div_iff₀ (hα j)] at ht
    have hle : (T x j ∩ T y j).card ≤ (N j y ∩ T x j).card := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨hx', hy'⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hT y j hy')).1, hx'⟩
    have hd' : 0 < (d j : ℝ) := by exact_mod_cast hd j
    have hfrac := div_le_div_of_nonneg_right
      (by exact_mod_cast hle : ((T x j ∩ T y j).card : ℝ) ≤ (N j y ∩ T x j).card)
      hd'.le
    linarith
  refine ⟨x, i, threshold, X', T x, x.property, hthreshold, ?_, ?_, fun j => ⟨hT x j, hTd x j⟩,
    ?_, ?_⟩
  · intro y hy
    exact Finset.property_of_mem_map_subtype F hy
  · simpa only [X', Finset.card_map, ← Fintype.card_coe X] using hx
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    have hz' : P z := (Finset.mem_filter.mp hz).2
    exact hbound z i threshold hz'.1
  · intro y hy j
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    have hz' : P z := (Finset.mem_filter.mp hz).2
    have hlower : -1 ≤ (∑ k, v x j k * v z j k) := by
      by_cases heq : j = i
      · subst j
        exact hthreshold.trans hz'.1
      · exact hz'.2 j heq
    simpa only [Function.Embedding.subtype_apply, neg_mul, one_mul, sub_eq_add_neg] using
      hbound z j (-1) hlower

end MulticolourRamsey

end

namespace MulticolourRamsey

theorem _root_.solution
    {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (X : Finset V) (hX : X.Nonempty) (Y : Fin r → Finset V)
    (N : Fin r → V → Finset V) (d : Fin r → ℕ) (α : Fin r → ℝ)
    (hd : ∀ j, 0 < d j) (hα : ∀ j, 0 < α j)
    (hdeg : ∀ x ∈ X, ∀ j, d j ≤ (N j x ∩ Y j).card) :
    ∃ (x : V) (i : Fin r) (threshold : ℝ) (X' : Finset V) (Y' : Fin r → Finset V),
      x ∈ X ∧ -1 ≤ threshold ∧ X' ⊆ X ∧
      (1 / (3 : ℝ) ^ (4 * r)) * Real.exp (-(4 * (r : ℝ) * Real.sqrt r) *
        Real.sqrt (threshold + 1)) * (X.card : ℝ) ≤ (X'.card : ℝ) ∧
      (∀ j, Y' j ⊆ N j x ∩ Y j ∧ (Y' j).card = d j) ∧
      (∀ y ∈ X', (d i : ℝ) / (Y i).card + threshold * α i ≤
        ((N i y ∩ Y' i).card : ℝ) / d i) ∧
      (∀ y ∈ X', ∀ j, (d j : ℝ) / (Y j).card - α j ≤
        ((N j y ∩ Y' j).card : ℝ) / d j) := MulticolourRamsey.density_step_lemma_2_2 hr X hX Y N d α hd hα hdeg
end MulticolourRamsey
