-- Prove2me | solution 1 for FoxmanQFT.corollary_4_24
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:39:29.051712+00:00
-- url     : https://prove2.me/submissions/eab94f2f-0ff1-40fe-a491-11076f9c5dce

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams
import Theorems.hex_70.hex_42.Thm_FoxmanQFT_corollary_4_23

set_option autoImplicit false

namespace C424Aux

open SemisimpleQFT

/-- A diagonal entry is bounded by the spectral norm. -/
lemma entry_le_specNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (k : ι) :
    ‖A k k‖ ≤ QAlgorithms.specNorm A := by
  unfold QAlgorithms.specNorm
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single k (1 : ℂ))
  have h1 : ‖(EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ ι)‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have hcomp : A k k = ((EuclideanSpace.equiv ι ℂ).symm
      (A.mulVec (EuclideanSpace.single k (1 : ℂ)).ofLp)) k := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, EuclideanSpace.single]
  rw [hcomp]
  exact PiLp.norm_apply_le _ k

end C424Aux

open C424Aux SemisimpleQFT FoxmanQFT in
theorem solution :
    ∃ C : ℝ, ∀ (n d : ℕ) (S : Set (Diagram n)) (Λ J : Type) [Fintype J] [DecidableEq J]
      (F : FourierData (diagramAlgebra S d) Λ J),
      IsStdFamily n d S → IsOrthogonalForm F → 0 < d →
      (Nat.card S : ℝ) / Real.sqrt (d : ℝ) ≤ 1 / 2 →
      ∀ i j : J, F.lab i = F.lab j →
        |(diagBasis S d).norm (F.E i j) ^ 2 * ((d : ℝ) ^ n / (schurMult F i : ℝ)) - 1| ≤
            C * (Nat.card S : ℝ) / Real.sqrt (d : ℝ) ∧
        |(diagBasis S d).norm (F.E i j) * Real.sqrt ((d : ℝ) ^ n / (schurMult F i : ℝ)) - 1| ≤
            C * (Nat.card S : ℝ) / Real.sqrt (d : ℝ) := by
  obtain ⟨C, hC⟩ := corollary_4_23
  refine ⟨C, ?_⟩
  intro n d S Λ J _ _ F hS hF hd hδ i j hij
  have h3 := (hC n d S Λ J F hS hF).2.2.2 hd hδ
  set p : F.Idx := ⟨(i, j), hij⟩ with hp
  have hentry := (entry_le_specNorm _ p).trans h3
  -- compute the diagonal entry
  set x := (diagBasis S d).norm (F.E i j) with hx
  set m := (schurMult F i : ℝ) with hm
  have hinner : (diagBasis S d).inner (F.EI p) (F.EI p) = ((x ^ 2 : ℝ) : ℂ) := by
    simp only [CompBasis.inner, CompBasis.norm, hx, FourierData.EI, hp, FourierData.Idx.row,
      FourierData.Idx.col]
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg _))]
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.conj_mul']
  have hsq : ((Real.sqrt m : ℝ) : ℂ) * ((Real.sqrt m : ℝ) : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hM : ((((d : ℝ) ^ n : ℝ) : ℂ) • compGramFourier F - 1) p p =
      (((x ^ 2 * ((d : ℝ) ^ n / m) - 1 : ℝ)) : ℂ) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, compGramFourier, Matrix.of_apply,
      smul_eq_mul]
    rw [hinner]
    have hrow : p.row = i := rfl
    rw [hrow, hsq]
    push_cast
    ring
  rw [hM, Complex.norm_real, Real.norm_eq_abs] at hentry
  refine ⟨hentry, ?_⟩
  have hq : 0 ≤ (d : ℝ) ^ n / m := div_nonneg (by positivity) (Nat.cast_nonneg _)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  set y := x * Real.sqrt ((d : ℝ) ^ n / m) with hy
  have hy0 : 0 ≤ y := mul_nonneg hx0 (Real.sqrt_nonneg _)
  have hy2 : y ^ 2 = x ^ 2 * ((d : ℝ) ^ n / m) := by
    rw [hy, mul_pow, Real.sq_sqrt hq]
  have key : |y - 1| ≤ |y ^ 2 - 1| := by
    rw [show y ^ 2 - 1 = (y - 1) * (y + 1) by ring, abs_mul]
    have : 1 ≤ |y + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith [abs_nonneg (y - 1)]
  rw [hy2] at key
  exact key.trans hentry
