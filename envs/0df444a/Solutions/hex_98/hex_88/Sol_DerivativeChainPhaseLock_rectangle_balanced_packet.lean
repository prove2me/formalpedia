-- Prove2me | solution 1 for DerivativeChainPhaseLock.rectangle_balanced_packet
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:55:27.236141+00:00
-- url     : https://prove2.me/submissions/abf47eae-9b32-44e6-a14c-28eb06789123

import Mathlib
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_d2.hex_23.Def_DerivativeChainAnalytic_RectangleGeometry
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_c9.hex_f7.Thm_DerivativeChainPhaseLock_rectangle_history_actual
import Theorems.hex_eb.hex_31.Thm_DerivativeChainPhaseLock_rectangle_radical_bound
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate


set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate
namespace DerivativeChainPhaseLock













theorem rectangle_history_start (x y b : ℝ) (k : Fin 4) :
    rectangleHistory x y b k 0=0 := by fin_cases k <;> rfl

theorem rectangle_history_endpoint (x y b : ℝ) (k : Fin 4) :
    rectangleHistory x y b k 3=rectangleRoots x y k := by fin_cases k <;> rfl



end DerivativeChainPhaseLock



set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock

theorem rectangle_roots_sqnorm (x y : ℝ) (i : Fin 4) :
    ‖rectangleRoots x y i‖^2=x^2+y^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  fin_cases i <;> simp [rectangleRoots,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem rectangle_last_step_norm (x y b : ℝ) (i : Fin 4) :
    ‖rectangleHistory x y b i 3-rectangleHistory x y b i 2‖ =
      Real.sqrt ((x-b)^2+y^2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  fin_cases i <;> simp [rectangleHistory,rectangleRoots,Complex.mul_re,Complex.mul_im] <;> ring

theorem rectangle_history_cost (x y b : ℝ) (hb : 0 ≤ b) (i : Fin 4) :
    chainCost (rectangleHistory x y b i)=b+Real.sqrt ((x-b)^2+y^2) := by
  have hs : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 ≤ Real.sqrt (3:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hq : 0 ≤ b/Real.sqrt 3 := div_nonneg hb hs.le
  have hqb : b/Real.sqrt 3 ≤ b := (div_le_iff₀ hs).mpr (by
    have hh := mul_nonneg hb (sub_nonneg.mpr hs1)
    nlinarith only [hh])
  have hdiff : 0 ≤ b-b/Real.sqrt 3 := sub_nonneg.mpr hqb
  have hnormq : ‖((b/Real.sqrt 3:ℝ):ℂ)‖=b/Real.sqrt 3 := Complex.norm_of_nonneg hq
  have hnormdiff : ‖(b:ℂ)-((b/Real.sqrt 3:ℝ):ℂ)‖=b-b/Real.sqrt 3 := by
    rw [← Complex.ofReal_sub]
    exact Complex.norm_of_nonneg hdiff
  have hnormrev : ‖((b/Real.sqrt 3:ℝ):ℂ)-(b:ℂ)‖=b-b/Real.sqrt 3 := by
    rw [norm_sub_rev]
    exact hnormdiff
  have hnormneg : ‖-(b:ℂ)-(-((b/Real.sqrt 3:ℝ):ℂ))‖=b-b/Real.sqrt 3 := by
    rw [neg_sub_neg]
    exact hnormrev
  have hsplit : chainCost (rectangleHistory x y b i)=
      ‖rectangleHistory x y b i 1-rectangleHistory x y b i 0‖+
      ‖rectangleHistory x y b i 2-rectangleHistory x y b i 1‖+
      ‖rectangleHistory x y b i 3-rectangleHistory x y b i 2‖ := by
    simp [chainCost,Fin.sum_univ_succ,add_assoc]
  rw [hsplit,rectangle_last_step_norm]
  fin_cases i
  all_goals first
    | change ‖((b/Real.sqrt 3:ℝ):ℂ)-0‖+‖(b:ℂ)-((b/Real.sqrt 3:ℝ):ℂ)‖+
        Real.sqrt ((x-b)^2+y^2)=b+Real.sqrt ((x-b)^2+y^2)
    | change ‖-((b/Real.sqrt 3:ℝ):ℂ)-0‖+‖-(b:ℂ)-(-((b/Real.sqrt 3:ℝ):ℂ))‖+
        Real.sqrt ((x-b)^2+y^2)=b+Real.sqrt ((x-b)^2+y^2)
  all_goals simp only [sub_zero,norm_neg,hnormq,hnormdiff,hnormneg]
  all_goals ring

theorem rectangle_source (x y : ℝ) (hxy : x^2+y^2=1) :
    (fromRoots (rectangleRoots x y)).Monic ∧
    (fromRoots (rectangleRoots x y)).natDegree=4 ∧
    ∀ z : ℂ, (fromRoots (rectangleRoots x y)).eval z=0 → ‖z‖ ≤ 1 := by
  refine ⟨Polynomial.monic_prod_X_sub_C _ Finset.univ,?_,?_⟩
  · unfold fromRoots
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  · intro z hz
    simp only [fromRoots,eval_prod,eval_sub,eval_X,eval_C] at hz
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    have he : z=rectangleRoots x y i := sub_eq_zero.mp hi
    rw [he]
    have hs : ‖rectangleRoots x y i‖^2 ≤ (1:ℝ)^2 := by
      rw [rectangle_roots_sqnorm,hxy]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hs

theorem rectangle_uniform_variance (x y : ℝ)
    (L : FiniteBalancedHistoryLaw (rectangleRoots x y) 0 (Fin 4))
    (hw : ∀ i, L.weights i=1/4)
    (hend : ∀ i, L.paths i 3=rectangleRoots x y i) :
    L.endpointVariance=x^2+y^2 := by
  change (∑ i, L.weights i*‖L.paths i (Fin.last 3)-0‖^2)=x^2+y^2
  simp_rw [show Fin.last 3=(3:Fin 4) from rfl,hw,hend,sub_zero,rectangle_roots_sqnorm]
  norm_num [Fin.sum_univ_succ] <;> ring



end DerivativeChainPhaseLock



set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainFiniteHistory
open DerivativeChainPhaseLock











theorem solution (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hxy : x^2+y^2=1) :
    (_root_.DerivativeChainPrivate.fromRoots (_root_.DerivativeChainPhaseLock.rectangleRoots x y)).Monic ∧
    (_root_.DerivativeChainPrivate.fromRoots (_root_.DerivativeChainPhaseLock.rectangleRoots x y)).natDegree=4 ∧
    (∀ z : ℂ, (_root_.DerivativeChainPrivate.fromRoots (_root_.DerivativeChainPhaseLock.rectangleRoots x y)).eval z=0 → ‖z‖ ≤ 1) ∧
    ∃ L : _root_.DerivativeChainFiniteHistory.FiniteBalancedHistoryLaw (_root_.DerivativeChainPhaseLock.rectangleRoots x y) 0 (Fin 4),
      (∀ i, L.weights i=1/4) ∧
      (∀ i, L.paths i=_root_.DerivativeChainPhaseLock.rectangleHistory x y (Real.sqrt (x^2-y^2)) i) ∧
      (∀ i, L.paths i 3=_root_.DerivativeChainPhaseLock.rectangleRoots x y i) ∧
      (∀ i, _root_.DerivativeChainPrivate.chainCost (L.paths i) ≤ 5/4) ∧
      L.endpointVariance=1 ∧
      L.meanSquareCost ≤ (25/16)*L.endpointVariance := by
  have hsrc := _root_.DerivativeChainPhaseLock.rectangle_source x y hxy
  refine ⟨hsrc.1,hsrc.2.1,hsrc.2.2,?_⟩
  let b : ℝ := Real.sqrt (x^2-y^2)
  have hx : 0 ≤ x := hy.trans hyx
  have harg : 0 ≤ x^2-y^2 := sub_nonneg.mpr ((sq_le_sq₀ hy hx).mpr hyx)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hbsq : b^2=x^2-y^2 := Real.sq_sqrt harg
  let L : _root_.DerivativeChainFiniteHistory.FiniteBalancedHistoryLaw (_root_.DerivativeChainPhaseLock.rectangleRoots x y) 0 (Fin 4) := {
    weights := fun _ => 1/4
    nonneg := by intro i; norm_num
    total := by norm_num
    paths := _root_.DerivativeChainPhaseLock.rectangleHistory x y b
    actual := fun i => _root_.DerivativeChainPhaseLock.rectangle_history_actual x y b hbsq i
    start := fun i => _root_.DerivativeChainPhaseLock.rectangle_history_start x y b i
    balanced := by
      change (∑ i : Fin 4, ((1/4:ℝ):ℂ)*_root_.DerivativeChainPhaseLock.rectangleHistory x y b i 3)=0
      simp_rw [_root_.DerivativeChainPhaseLock.rectangle_history_endpoint]
      norm_num [Fin.sum_univ_succ,_root_.DerivativeChainPhaseLock.rectangleRoots,Matrix.cons_val_two,Matrix.cons_val_three,
        Matrix.head_cons,Matrix.tail_cons] <;> ring }
  have hw (i : Fin 4) : L.weights i=1/4 := rfl
  have hz (i : Fin 4) : L.paths i=_root_.DerivativeChainPhaseLock.rectangleHistory x y b i := rfl
  have hend (i : Fin 4) : L.paths i 3=_root_.DerivativeChainPhaseLock.rectangleRoots x y i := _root_.DerivativeChainPhaseLock.rectangle_history_endpoint x y b i
  have hv : L.endpointVariance=1 := (_root_.DerivativeChainPhaseLock.rectangle_uniform_variance x y L hw hend).trans hxy
  have hcost (i : Fin 4) : _root_.DerivativeChainPrivate.chainCost (L.paths i) ≤ 5/4 := by
    rw [hz,_root_.DerivativeChainPhaseLock.rectangle_history_cost x y b hb]
    exact _root_.DerivativeChainPhaseLock.rectangle_radical_bound x y b (Real.sqrt ((x-b)^2+y^2)) hx hb
      (Real.sqrt_nonneg _) hxy hbsq (Real.sq_sqrt (by positivity))
  have hcostsq (i : Fin 4) : _root_.DerivativeChainPrivate.chainCost (L.paths i)^2 ≤ (25/16:ℝ) := by
    have hnonneg : 0 ≤ _root_.DerivativeChainPrivate.chainCost (L.paths i) := by unfold _root_.DerivativeChainPrivate.chainCost; positivity
    have hs := (sq_le_sq₀ hnonneg (by norm_num : 0 ≤ (5/4:ℝ))).mpr (hcost i)
    norm_num at hs
    exact hs
  have hbudget : L.meanSquareCost ≤ (25/16)*L.endpointVariance := by
    rw [hv,mul_one]
    calc
      L.meanSquareCost = ∑ i, L.weights i*_root_.DerivativeChainPrivate.chainCost (L.paths i)^2 := rfl
      _ ≤ ∑ i, L.weights i*(25/16) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hcostsq i) (L.nonneg i)
      _ = 25/16 := by rw [← Finset.sum_mul,L.total,one_mul]
  exact ⟨L,hw,hz,hend,hcost,hv,hbudget⟩
