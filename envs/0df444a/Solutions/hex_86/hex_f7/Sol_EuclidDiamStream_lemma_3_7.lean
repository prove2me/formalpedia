-- Prove2me | solution 1 for EuclidDiamStream.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:41:02.110472+00:00
-- url     : https://prove2.me/submissions/e1ac5091-d094-4b93-9156-59406623c232

import Mathlib
import Definitions.hex_89.hex_ef.Def_EuclidDiamStream_hamBall

section
open scoped Matrix.Norms.L2Operator

namespace EuclidDiamStream.Dev.L37

open EuclidDiamStream Finset Matrix

variable {d : ℕ}

/-- the character `χ_S(x)`; `S` is given as a point of the cube. -/
def chi (S x : Cube d) : ℝ := ∏ i, if S i && x i then (-1 : ℝ) else 1

lemma chi_comm (S x : Cube d) : chi S x = chi x S := by
  unfold chi; exact prod_congr rfl (fun i _ => by rw [Bool.and_comm])

lemma sum_chi_mul (S T : Cube d) :
    ∑ x : Cube d, chi S x * chi T x = if S = T then (2 : ℝ) ^ d else 0 := by
  have h : ∀ x : Cube d, chi S x * chi T x
      = ∏ i, ((if S i && x i then (-1 : ℝ) else 1) * (if T i && x i then (-1 : ℝ) else 1)) := by
    intro x; unfold chi; rw [prod_mul_distrib]
  simp only [h]
  have h2 := (Fintype.prod_sum (fun (i : Fin d) (b : Bool) =>
    (if S i && b then (-1 : ℝ) else 1) * (if T i && b then (-1 : ℝ) else 1))).symm
  rw [h2]
  have h3 : ∀ i, (∑ b : Bool, (if S i && b then (-1 : ℝ) else 1) * (if T i && b then (-1 : ℝ) else 1))
      = if S i = T i then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases S i <;> cases T i <;> norm_num
  simp only [h3]
  split
  · rename_i hST; subst hST; simp
  · rename_i hST
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hST
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- number of coordinates in `S`. -/
def wt (S : Cube d) : ℕ := (univ.filter (fun i => S i = true)).card

lemma wt_eq_sum (S : Cube d) : (wt S : ℝ) = ∑ i, if S i then (1 : ℝ) else 0 := by
  rw [wt, sum_boole]

lemma wt_le (S : Cube d) : wt S ≤ d :=
  (card_filter_le _ _).trans (by simp)

/-- Sum of characters over the `S` containing a set `A` that misses some coordinate of `w`. -/
lemma sum_chi_contain (A : Finset (Fin d)) (w : Cube d) (i : Fin d) (hiA : i ∉ A) (hiw : w i = true) :
    ∑ S : Cube d, (∏ j ∈ A, if S j then (1 : ℝ) else 0) * chi S w = 0 := by
  have h : ∀ S : Cube d, (∏ j ∈ A, if S j then (1 : ℝ) else 0) * chi S w
      = ∏ j, ((if j ∈ A then (if S j then (1 : ℝ) else 0) else 1)
          * (if S j && w j then (-1 : ℝ) else 1)) := by
    intro S
    rw [prod_mul_distrib]
    unfold chi
    rw [Fintype.prod_ite_mem]
  simp only [h]
  have h2 := (Fintype.prod_sum (fun (j : Fin d) (b : Bool) =>
    (if j ∈ A then (if b then (1 : ℝ) else 0) else 1)
          * (if b && w j then (-1 : ℝ) else 1))).symm
  rw [h2]
  exact prod_eq_zero (mem_univ i) (by rw [Fintype.sum_bool]; simp [hiA, hiw])

lemma sum_wt_pow (m : ℕ) (w : Cube d) (hm : m < wt w) :
    ∑ S : Cube d, (wt S : ℝ) ^ m * chi S w = 0 := by
  have h : ∀ S : Cube d, (wt S : ℝ) ^ m
      = ∑ g : Fin m → Fin d, ∏ j ∈ univ.image g, (if S j then (1 : ℝ) else 0) := by
    intro S
    rw [wt_eq_sum, Fintype.sum_pow]
    refine sum_congr rfl (fun g _ => ?_)
    rw [prod_image']
    intro a ha
    by_cases hS : S (g a) = true
    · rw [if_pos hS]; symm
      apply prod_eq_one
      intro b hb
      rw [(mem_filter.mp hb).2, if_pos hS]
    · rw [if_neg hS]; symm
      exact prod_eq_zero (i := a) (by simp) (by rw [if_neg hS])
  simp only [h, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero (fun g _ => ?_)
  have hc : (univ.image g).card < wt w :=
    lt_of_le_of_lt (card_image_le.trans (by simp)) hm
  obtain ⟨i, hi, hni⟩ := exists_mem_notMem_of_card_lt_card (s := univ.image g)
    (t := univ.filter (fun i => w i = true)) hc
  exact sum_chi_contain _ w i hni (mem_filter.mp hi).2

lemma sum_poly (p : Polynomial ℝ) (w : Cube d) (hp : p.natDegree < wt w) :
    ∑ S : Cube d, p.eval (wt S : ℝ) * chi S w = 0 := by
  simp only [Polynomial.eval_eq_sum_range, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero (fun m hm => ?_)
  have : m < wt w := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hm)) hp
  simp only [mul_assoc, ← mul_sum, sum_wt_pow m w this, mul_zero]

def xo (z x : Cube d) : Cube d := fun i => xor (z i) (x i)

lemma chi_xo (S z x : Cube d) : chi S z * chi S x = chi S (xo z x) := by
  unfold chi xo; rw [← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  cases S i <;> cases z i <;> cases x i <;> norm_num

lemma wt_xo (z x : Cube d) : wt (xo z x) = ham x z := by
  unfold wt ham hammingDist xo
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  cases z i <;> cases x i <;> simp

noncomputable def specMat (lam : Cube d → ℝ) : Matrix (Cube d) (Cube d) ℝ :=
  fun z x => (∑ S, lam S * chi S z * chi S x) / 2 ^ d

lemma norm_specMat_le (lam : Cube d → ℝ) (C : ℝ) (hC : 0 ≤ C) (hlam : ∀ S, |lam S| ≤ C) :
    ‖specMat lam‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun v => ?_)
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  set a : Cube d → ℝ := fun S => ∑ x, chi S x * v x with ha
  -- Parseval
  have par : ∀ b : Cube d → ℝ, ∑ z, (∑ S, b S * chi S z) ^ 2 = 2 ^ d * ∑ S, b S ^ 2 := by
    intro b
    have e : ∀ z, (∑ S, b S * chi S z) ^ 2
        = ∑ S, ∑ T, (b S * b T) * (chi S z * chi T z) := by
      intro z
      rw [sq, sum_mul_sum]
      exact sum_congr rfl (fun S _ => sum_congr rfl (fun T _ => by ring))
    simp only [e]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun S _ => ?_)
    rw [sum_comm]
    simp only [← mul_sum, sum_chi_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    ring
  have inv : ∀ z, (∑ S, a S * chi S z) = 2 ^ d * v z := by
    intro z
    simp only [ha, sum_mul]
    rw [sum_comm]
    have e : ∀ x, ∑ S, chi S x * v x * chi S z = (if x = z then (2 : ℝ) ^ d else 0) * v x := by
      intro x
      rw [← sum_chi_mul x z, sum_mul]
      refine sum_congr rfl (fun S _ => ?_)
      rw [chi_comm x S, chi_comm z S]; ring
    simp only [e, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have hv : ∑ S, a S ^ 2 = 2 ^ d * ∑ z, v z ^ 2 := by
    have := par a
    simp only [inv, mul_pow, ← mul_sum] at this
    have h3 : (2 : ℝ) ^ d * (∑ S, a S ^ 2) = 2 ^ d * (2 ^ d * ∑ z, v z ^ 2) := by
      rw [← this]; ring
    exact mul_left_cancel₀ h2.ne' h3
  have hMv : ∀ z, (specMat lam *ᵥ v) z = (∑ S, (lam S * a S / 2 ^ d) * chi S z) := by
    intro z
    simp only [mulVec, dotProduct, specMat, ha, sum_div, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun S _ => sum_congr rfl (fun x _ => ?_))
    ring
  have key : ∑ z, (specMat lam *ᵥ v) z ^ 2 ≤ C ^ 2 * ∑ z, v z ^ 2 := by
    simp only [hMv]
    rw [par]
    have : ∑ S, (lam S * a S / 2 ^ d) ^ 2 ≤ ∑ S, C ^ 2 * a S ^ 2 / (2 ^ d) ^ 2 := by
      refine sum_le_sum (fun S _ => ?_)
      rw [div_pow, mul_pow]
      have : lam S ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs (lam S)]; exact pow_le_pow_left₀ (abs_nonneg _) (hlam S) 2
      gcongr
    refine le_trans (mul_le_mul_of_nonneg_left this h2.le) (le_of_eq ?_)
    rw [← sum_div, ← mul_sum, hv]
    field_simp
  have h4 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Cube d) (n := Cube d)).trans
      LinearMap.toContinuousLinearMap (specMat lam) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact key
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg _)) h4

end EuclidDiamStream.Dev.L37

namespace EuclidDiamStream

open Dev.L37 Finset

theorem chk_lemma_3_7 (d τ : ℕ) (q : Polynomial ℝ) (hq : q.natDegree ≤ τ)
    (hbound : ∀ j : ℕ, 1 ≤ j → j ≤ d → |q.eval (j : ℝ)| ≤ 1) (hq0 : -1 < q.eval 0) :
    ∃ M : Matrix (Cube d) (Cube d) ℝ,
      (∀ x z, τ < ham x z → M z x = 1) ∧
      ‖M‖ ≤ 2 ^ d / (1 + q.eval 0) := by
  set C : ℝ := 2 ^ d / (1 + q.eval 0) with hC
  have hpos : 0 < 1 + q.eval 0 := by linarith
  have hC0 : 0 ≤ C := by positivity
  set zero : Cube d := fun _ => false with hzero
  have wt0 : wt zero = 0 := by simp [wt, hzero]
  set lam : Cube d → ℝ := fun S =>
    (if S = zero then (2 : ℝ) ^ d else 0) - C * q.eval (wt S : ℝ) with hlam
  refine ⟨specMat lam, ?_, norm_specMat_le lam C hC0 ?_⟩
  · intro x z h
    have h1 : ∀ S : Cube d, lam S * chi S z * chi S x
        = (if S = zero then (2 : ℝ) ^ d else 0) * chi S (xo z x)
          - C * (q.eval (wt S : ℝ) * chi S (xo z x)) := by
      intro S
      rw [mul_assoc, chi_xo]; simp only [hlam]; ring
    have h2 : ∑ S : Cube d, q.eval (wt S : ℝ) * chi S (xo z x) = 0 :=
      sum_poly q _ (by rw [wt_xo]; omega)
    have h3 : chi zero (xo z x) = 1 := by simp [chi, hzero]
    unfold specMat
    simp only [h1, sum_sub_distrib, ← mul_sum, h2, mul_zero, sub_zero, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true, h3, mul_one]
    exact div_self (by positivity)
  · intro S
    simp only [hlam]
    split
    · rename_i h
      subst h
      rw [wt0, Nat.cast_zero]
      have : (2 : ℝ) ^ d - C * q.eval 0 = C := by
        rw [hC]; field_simp; ring
      rw [this, abs_of_nonneg hC0]
    · rename_i h
      have hw : 1 ≤ wt S := by
        refine card_pos.mpr ?_
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact ⟨i, by simpa [hzero] using hi⟩
      rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg hC0]
      exact mul_le_of_le_one_right hC0 (hbound _ hw (wt_le S))

end EuclidDiamStream
end

theorem solution : type_of% @EuclidDiamStream.chk_lemma_3_7 := @EuclidDiamStream.chk_lemma_3_7
