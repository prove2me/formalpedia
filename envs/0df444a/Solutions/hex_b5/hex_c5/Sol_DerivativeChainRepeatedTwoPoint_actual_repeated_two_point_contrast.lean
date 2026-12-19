-- Prove2me | solution 1 for DerivativeChainRepeatedTwoPoint.actual_repeated_two_point_contrast
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:03:53.717296+00:00
-- url     : https://prove2.me/submissions/ec042ac5-0dba-40bc-8aeb-ab92245f31f7

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_b2.hex_8f.Def_DerivativeChainAnalytic_BarycentricMoments
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_7d.hex_72.Def_DerivativeChainAnalytic_RepeatedTwoPointStatements
import Definitions.hex_74.hex_dc.Def_DerivativeChainAnalytic_RootProbabilityExtension
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_76.hex_8f.Def_DerivativeChainContinuation_ComplexHistories
import Definitions.hex_3c.hex_4a.Def_DerivativeChainContinuation_GreedyActual
import Definitions.hex_89.hex_64.Def_DerivativeChainContinuation_PositiveGreedyChain
import Definitions.hex_d6.hex_f7.Def_DerivativeChainContinuation_PositiveSpokeClosure
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_98.hex_12.Def_DerivativeChainPrivate_SpokeRows
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
import Theorems.hex_d1.hex_ff.Thm_DerivativeChainContinuation_actual_greedy_chain_exists
import Theorems.hex_91.hex_56.Thm_DerivativeChainContinuation_complexEndpointCost_attained
import Theorems.hex_51.hex_a7.Thm_DerivativeChainContinuation_complexRowHistoryCost_attained
import Theorems.hex_41.hex_e6.Thm_DerivativeChainContinuation_complex_tower_factor
import Theorems.hex_e6.hex_83.Thm_DerivativeChainContinuation_finite_weighted_variance
import Theorems.hex_dd.hex_e1.Thm_DerivativeChainContinuation_positive_actual_greedy_geodesic
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_c3.hex_f4.Thm_DerivativeChainPhaseLock_root_probability_extension
import Theorems.hex_33.hex_67.Thm_DerivativeChainPrefixLaws_bounded_fiber_concave_min_sparse
import Theorems.hex_43.hex_91.Thm_DerivativeChainPrefixLaws_finite_linear_duality_of_min
import Theorems.hex_c1.hex_a5.Thm_DerivativeChainPrefixLaws_history_law_endpoint_weights
import Theorems.hex_af.hex_29.Thm_DerivativeChainPrefixLaws_linear_row_root_eq_centroid
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
import Theorems.hex_8f.hex_98.Thm_DerivativeChainPrivate_exists_nonpos_of_probability_mean_zero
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
namespace DerivativeChainRepeatedTwoPoint
end DerivativeChainRepeatedTwoPoint

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

theorem repeated_degree (k : ℕ) : (repeatedPolynomial k).natDegree=4*k := by
  rw [repeatedPolynomial,natDegree_pow]
  have h : (X^2-1 : ℂ[X]).natDegree=2 := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (n:=2) (r:=(1:ℂ)))
  rw [h]
  omega

theorem repeated_monic (k : ℕ) : (repeatedPolynomial k).Monic := by
  apply Monic.pow
  simpa only [C_1] using monic_X_pow_sub_C (1:ℂ) (by decide : 2 ≠ 0)

theorem repeated_coefficient_norm (k j : ℕ) (hj : j ≤ 2*k) :
    ‖(repeatedPolynomial k).coeff (4*k-2*j)‖=((2*k).choose j:ℝ) := by
  have he : expand ℂ 2 ((X+C (-1:ℂ))^(2*k))=repeatedPolynomial k := by
    simp [repeatedPolynomial,map_pow,sub_eq_add_neg]
  rw [← he,show 4*k-2*j=2*(2*k-j) by omega,coeff_expand_mul' (by decide : 0<2),coeff_X_add_C_pow]
  rw [show 2*k-(2*k-j)=j by omega,Nat.choose_symm hj]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]

theorem coefficientRadius_nonneg (p : ℂ[X]) (m : ℕ) : 0 ≤ coefficientRadius p m :=
  Real.rpow_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) _

theorem repeated_final_radius (k : ℕ) :
    coefficientRadius (repeatedPolynomial k) (repeatedPolynomial k).natDegree=1 := by
  have hzero : ‖(repeatedPolynomial k).coeff 0‖=1 := by
    simpa only [show 4*k-2*(2*k)=0 by omega,Nat.choose_self,Nat.cast_one] using repeated_coefficient_norm k (2*k) le_rfl
  simp only [coefficientRadius,Nat.sub_self,hzero,Nat.choose_self,Nat.cast_one,div_one,Real.one_rpow]

end
end DerivativeChainRepeatedTwoPoint

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem actual_complex_source_natDegree {n : ℕ} (a : Fin (n+1) → ℂ) :
    (fromRoots a).natDegree=n+1 := by
  simp only [fromRoots]
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
  simp

end DerivativeChainContinuation

end

section
open Polynomial DerivativeChainPrivate
set_option autoImplicit false



set_option autoImplicit false

namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial







theorem chainCost_scale {n : ℕ} (z : Fin n → ℂ) (c : ℂ) :
    chainCost (fun i => c * z i) = ‖c‖ * chainCost z := by
  simp only [chainCost, ← mul_sub, norm_mul, Finset.mul_sum]

end DerivativeChainPrivate



set_option autoImplicit false
open scoped BigOperators

namespace DerivativeChainPrivate







theorem chainCost_translate {n : ℕ} (z : Fin n → ℂ) (u : ℂ) :
    chainCost (fun i => z i + u) = chainCost z := by
  simp only [chainCost, add_sub_add_right_eq_sub]

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open scoped BigOperators
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
open scoped BigOperators
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

theorem iterate_derivative_comp_affine (p : Polynomial ℂ) (a c : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C a+C c*X)) =
      C (c^k)*(derivative^[k] p).comp (C a+C c*X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,derivative_C_mul,derivative_comp]
    simp only [derivative_add,derivative_C,derivative_mul,zero_mul,derivative_X,
      mul_one,zero_add,Function.iterate_succ_apply']
    rw [pow_succ,C_mul]
    ring

theorem chainCost_affine {n : ℕ} (z : Fin n → ℂ) (a c : ℂ) :
    chainCost (fun i => a+c*z i) = ‖c‖*chainCost z := by
  have hfun : (fun i => a+c*z i) = (fun i => c*z i+a) := by funext i; ring
  rw [hfun,chainCost_translate,chainCost_scale]

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
open Filter Topology
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace DerivativeChainPrivate
open Polynomial

end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem positive_spoke_rotation_comp (k r : ℕ) (Q : Polynomial ℝ)
    (ζ : ℂ) (hζ : ζ^k=1) :
    (spokePoly k r Q).comp (C 0+C ζ*X)=C (ζ^r)*spokePoly k r Q := by
  simp only [spokePoly,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.X_comp,
    C_0,zero_add,Polynomial.comp_assoc,mul_pow,←map_pow,hζ,map_one,one_mul]
  ring

theorem positive_spoke_rotation_row_root_iff {n : ℕ} (a : Fin (n+1) → ℂ)
    (k r : ℕ) (Q : Polynomial ℝ) (hp : fromRoots a=spokePoly k r Q)
    (ζ : ℂ) (hζ : ζ^k=1) (hζne : ζ≠0) (m : ℕ) (z : ℂ) :
    (row a m).eval (ζ*z)=0 ↔ (row a m).eval z=0 := by
  have he := congrArg (fun p : Polynomial ℂ => (derivative^[n+1-m] p).eval z)
    (positive_spoke_rotation_comp k r Q ζ hζ)
  rw [iterate_derivative_comp_affine,iterate_derivative_C_mul] at he
  simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X,zero_add] at he
  rw [←hp] at he
  change ζ^(n+1-m)*(row a m).eval (ζ*z)=ζ^r*(row a m).eval z at he
  constructor
  · intro hz
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hζne)
  · intro hz
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hζne)

theorem positive_greedy_rotation {n : ℕ} (a z : Fin (n+1) → ℂ)
    (k r : ℕ) (Q : Polynomial ℝ) (hk : 2 ≤ k)
    (hp : fromRoots a=spokePoly k r Q) (hz : IsGreedyChain a z)
    (ζ : ℂ) (hζ : ζ^k=1) : IsGreedyChain a (fun i => ζ*z i) := by
  have hζne : ζ≠0 := by intro h; rw [h,zero_pow (show k≠0 by omega)] at hζ; exact zero_ne_one hζ
  have hnorm : ‖ζ‖=1 := by
    have hpow : ‖ζ‖^k=(1 : ℝ)^k := by rw [←norm_pow,hζ,norm_one,one_pow]
    exact (pow_left_inj₀ (norm_nonneg ζ) (by positivity) (show k≠0 by omega)).mp hpow
  refine ⟨?_,?_⟩
  · intro i
    exact (positive_spoke_rotation_row_root_iff a k r Q hp ζ hζ hζne (i.val+1) (z i)).mpr (hz.1 i)
  · intro i w hw
    let v := w/ζ
    have hwfun : ζ*v=w := by dsimp only [v]; field_simp
    have hv := (positive_spoke_rotation_row_root_iff a k r Q hp ζ hζ hζne (i.val+2) v).mp
      (by rwa [hwfun])
    have h := hz.2 i v hv
    have hd (x y : ℂ) : ‖ζ*x-ζ*y‖=‖x-y‖ := by rw [←mul_sub,norm_mul,hnorm,one_mul]
    rw [←hwfun,hd,hd]
    exact h

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem complex_chainCost_snoc {n : ℕ} (z : Fin (n+1) → ℂ) (v : ℂ) :
    chainCost (Fin.snoc z v)=chainCost z+‖v-z (Fin.last n)‖ := by
  change (∑ i : Fin (n+1), ‖(Fin.snoc z v : Fin (n+2) → ℂ) i.succ-(Fin.snoc z v : Fin (n+2) → ℂ) i.castSucc‖)=
    (∑ i : Fin n, ‖z i.succ-z i.castSucc‖)+‖v-z (Fin.last n)‖
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,Fin.succ_last]

theorem complex_rowHistory_actual (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,UniformPolynomialStep r k) (z : Fin (n+1) → ℂ)
    (hz : IsComplexRowHistory r z) :
    ∀ i, (derivative^[n-i.val] (complexRowProduct r n)).eval (z i)=0 := by
  intro i
  obtain ⟨c,hc,heq⟩ := complex_tower_factor r n hstep i.val (by omega)
  obtain ⟨j,hj⟩ := hz i
  rw [heq,eval_mul,eval_C,hj]
  have he : (complexRowProduct r i.val).eval (r i.val j)=0 := by
    simp only [complexRowProduct,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  rw [he,mul_zero]
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_balanced_weights {n : ℕ} (a : Fin (n+1) → ℂ) :
    BalancedWeights a (complexCentroid a) (fun _ => (n+1:ℝ)⁻¹) := by
  refine ⟨(fun _ => by positivity),?_,?_⟩
  · simp [show (n:ℝ)+1 ≠ 0 by positivity]
  · rw [← Finset.mul_sum]
    push_cast
    rw [complexCentroid]
    ring

theorem rootLawSquareCost_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : ∀ i,0 ≤ w i) : 0 ≤ rootLawSquareCost a w :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

theorem ratioValues_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) {q : ℝ}
    (hq : q ∈ ratioValues a) : 0 ≤ q := by
  obtain ⟨w,hw,hv,rfl⟩ := hq
  exact div_nonneg (rootLawSquareCost_nonneg a w hw.1) hv.le

theorem kappa_le_of_weights {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : BalancedWeights a (complexCentroid a) w) (hv : 0 < rootLawVariance a w)
    (K : ℝ) (hcost : rootLawSquareCost a w ≤ K*rootLawVariance a w) : kappa a ≤ K := by
  have hb : BddBelow (ratioValues a) := ⟨0,fun q hq => ratioValues_nonneg a hq⟩
  have hm : rootLawSquareCost a w/rootLawVariance a w ∈ ratioValues a := ⟨w,hw,hv,rfl⟩
  exact (csInf_le hb hm).trans ((div_le_iff₀ hv).2 hcost)

theorem weighted_cost_difference {n : ℕ} (a : Fin (n+1) → ℂ)
    (w : Fin (n+1) → ℝ) (K : ℝ) :
    (∑ i,w i*((complexEndpointCost a (a i))^2-K*‖a i-complexCentroid a‖^2))=
      rootLawSquareCost a w-K*rootLawVariance a w := by
  simp only [rootLawSquareCost,rootLawVariance,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bellman_objectives_bddBelow {n : ℕ} (a : Fin (n+1) → ℂ) (K : ℝ) :
    BddBelow {q | ∃ w : Fin (n+1) → ℝ, BalancedWeights a (complexCentroid a) w ∧
      q=rootLawSquareCost a w-K*rootLawVariance a w} := by
  classical
  let f : Fin (n+1) → ℝ := fun i => (complexEndpointCost a (a i))^2-K*‖a i-complexCentroid a‖^2
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨f j,?_⟩
  rintro q ⟨w,hw,rfl⟩
  rw [← weighted_cost_difference]
  calc
    f j = ∑ i,w i*f j := by rw [← Finset.sum_mul,hw.2.1,one_mul]
    _ ≤ ∑ i,w i*f i := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ i)) (hw.1 i))

theorem bellmanValue_nonpos_of_weights {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : BalancedWeights a (complexCentroid a) w) (K : ℝ)
    (hcost : rootLawSquareCost a w ≤ K*rootLawVariance a w) : bellmanValue a K ≤ 0 := by
  have hm : rootLawSquareCost a w-K*rootLawVariance a w ∈
      {q | ∃ w : Fin (n+1) → ℝ, BalancedWeights a (complexCentroid a) w ∧
        q=rootLawSquareCost a w-K*rootLawVariance a w} := ⟨w,hw,rfl⟩
  exact (csInf_le (bellman_objectives_bddBelow a K) hm).trans (sub_nonpos.mpr hcost)

theorem endpoint_cost_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) (v : ℂ) :
    0 ≤ complexEndpointCost a v := by
  apply Real.sInf_nonneg
  rintro t ⟨z,hz,he,rfl⟩
  unfold chainCost
  positivity

theorem endpoint_cost_le_chain {n : ℕ} (a : Fin (n+1) → ℂ) (z : Fin (n+1) → ℂ)
    (hz : IsChain a z) : complexEndpointCost a (z (Fin.last n)) ≤ chainCost z := by
  unfold complexEndpointCost
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro t ⟨zz,hzz,he,rfl⟩
    unfold chainCost
    positivity
  · exact ⟨z,hz,rfl,rfl⟩

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
namespace DerivativeChainPhaseLock
noncomputable section

theorem actual_chain_at_source_slot {n : ℕ} (a : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    ∃ z : Fin (n+1) → ℂ,IsChain a z ∧ z (Fin.last n)=a j := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  obtain ⟨z,hz,he,hcost⟩ := complexRowHistoryCost_attained r n (a j) ⟨j,by rw [htop]⟩
  refine ⟨z,?_,he⟩
  intro i
  have h := complex_rowHistory_actual r n hstep z hz i
  simpa only [row,complexRowProduct,htop,fromRoots,
    show n+1-(i.val+1)=n-i.val by omega] using h

end
end DerivativeChainPhaseLock

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_row_centroid (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n, UniformPolynomialStep r k) (h : ℕ) (hh : h ≤ n) :
    complexCentroid (r h)=r 0 0 := by
  induction h with
  | zero => simp [complexCentroid]
  | succ h ih =>
    rw [uniform_step_centroid r h (hstep h (by omega)),ih (by omega)]

end
end DerivativeChainPrefixLaws

end

section
open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChain


theorem rootProbability_nonneg (P : ℂ[X]) (z : ℂ) (w : P.roots.toFinset) :
    0 ≤ rootProbability P z w := by
  exact div_nonneg (P.derivRootWeight_nonneg z w)
    (Finset.sum_nonneg fun v _ => P.derivRootWeight_nonneg z v)

end DerivativeChain



open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChainPrivate


end DerivativeChainPrivate


end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open scoped BigOperators

theorem finite_weighted_exists_le_mean {ι : Type} [Fintype ι]
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) :
    ∃ i, f i ≤ ∑ j, w j*f j := by
  have he : (∑ i, w i*(f i-∑ j, w j*f j))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_self]
  obtain ⟨i,hi⟩ := DerivativeChainPrivate.exists_nonpos_of_probability_mean_zero w _ hw hs he
  exact ⟨i,by linarith⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
universe v
namespace DerivativeChainPrefixLaws
noncomputable section

theorem chain_endpoint_slot {n : ℕ} (a : Fin (n+1) → ℂ) (z : Fin (n+1) → ℂ)
    (hz : IsChain a z) : ∃ j, z (Fin.last n)=a j := by
  have he : (∏ j, (z (Fin.last n)-a j))=0 := by
    simpa only [row,Fin.val_last,Nat.sub_self,Function.iterate_zero_apply,fromRoots,
      eval_prod,eval_sub,eval_X,eval_C] using hz (Fin.last n)
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp he
  exact ⟨j,sub_eq_zero.mp hj⟩

theorem kappa_le_of_history_law {n : ℕ} {a : Fin (n+1) → ℂ} {u : ℂ}
    {κ : Type v} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ)
    (hV : 0 < L.endpointVariance) (K : ℝ)
    (hcost : L.meanSquareCost ≤ K*L.endpointVariance) : kappa a ≤ K := by
  obtain ⟨W,hw,hvar,hC⟩ := history_law_endpoint_weights L
  apply kappa_le_of_weights a W hw (by rwa [hvar]) K
  rw [hvar]
  exact hC.trans hcost

theorem bellmanValue_nonpos_of_history_law {n : ℕ} {a : Fin (n+1) → ℂ} {u : ℂ}
    {κ : Type v} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ) (K : ℝ)
    (hcost : L.meanSquareCost ≤ K*L.endpointVariance) : bellmanValue a K ≤ 0 := by
  obtain ⟨W,hw,hvar,hC⟩ := history_law_endpoint_weights L
  apply bellmanValue_nonpos_of_weights a W hw K
  rw [hvar]
  exact hC.trans hcost

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem balanced_endpoint_minimizing_packet {n : ℕ} (a : Fin (n+1) → ℂ)
    (w : Fin (n+1) → ℝ) (hw : BalancedWeights a (complexCentroid a) w) :
    ∃ L : FiniteBalancedHistoryLaw a (complexCentroid a) (Fin (n+1)),
      L.weights=w ∧ (∀ j,L.paths j (Fin.last n)=a j) ∧
      (∀ j,chainCost (L.paths j)=complexEndpointCost a (a j)) ∧
      L.meanSquareCost=rootLawSquareCost a w ∧ L.endpointVariance=rootLawVariance a w := by
  have hex (j : Fin (n+1)) : ∃ z : Fin (n+1) → ℂ,IsChain a z ∧ z (Fin.last n)=a j ∧
      chainCost z=complexEndpointCost a (a j) :=
    complexEndpointCost_attained a (a j) (DerivativeChainPhaseLock.actual_chain_at_source_slot a j)
  choose paths hactual hend hcost using hex
  let L : FiniteBalancedHistoryLaw a (complexCentroid a) (Fin (n+1)) := {
    weights := w
    nonneg := hw.1
    total := hw.2.1
    paths := paths
    actual := hactual
    start := fun j => linear_row_root_eq_centroid a (paths j 0)
      (by simpa only [Fin.val_zero,zero_add] using hactual j 0)
    balanced := by simpa only [hend] using hw.2.2 }
  refine ⟨L,rfl,hend,hcost,?_,?_⟩
  · simp only [FiniteBalancedHistoryLaw.meanSquareCost,rootLawSquareCost,L,hcost]
  · simp only [FiniteBalancedHistoryLaw.endpointVariance,rootLawVariance,L,hend]

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

def NormalizedRootWeights {n : ℕ} (a : Fin (n+1) → ℂ) (μ : Fin (n+1) → ℝ) : Prop :=
  (∀ i,0 ≤ μ i) ∧ (∑ i,(μ i:ℂ)*(a i-complexCentroid a)=0) ∧
    (∑ i,μ i*‖a i-complexCentroid a‖^2=1)

theorem normalized_weights_of_balanced {n : ℕ} (a : Fin (n+1) → ℂ)
    (w : Fin (n+1) → ℝ) (hw : BalancedWeights a (complexCentroid a) w)
    (hD : 0<rootLawVariance a w) :
    NormalizedRootWeights a (fun i => w i/rootLawVariance a w) ∧
      (∑ i,(w i/rootLawVariance a w)*(complexEndpointCost a (a i))^2)=
        rootLawSquareCost a w/rootLawVariance a w := by
  have hs : (∑ i,(w i:ℂ))=1 := by simpa using congrArg (Complex.ofReal : ℝ → ℂ) hw.2.1
  have hm : (∑ i,(w i:ℂ)*(a i-complexCentroid a))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2.2,hs,one_mul,sub_self]
  refine ⟨⟨fun i => div_nonneg (hw.1 i) hD.le,?_,?_⟩,?_⟩
  · simp only [Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div,hm,zero_div]
  · simp only [div_mul_eq_mul_div,← Finset.sum_div]
    exact div_self hD.ne'
  · simp only [div_mul_eq_mul_div,← Finset.sum_div,rootLawSquareCost]

theorem balanced_weights_of_normalized {n : ℕ} (a : Fin (n+1) → ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : NormalizedRootWeights a μ) :
    ∃ w : Fin (n+1) → ℝ,BalancedWeights a (complexCentroid a) w ∧
      0<rootLawVariance a w ∧
      rootLawSquareCost a w/rootLawVariance a w=∑ i,μ i*(complexEndpointCost a (a i))^2 := by
  have hne : ∃ i,μ i ≠ 0 := by
    by_contra H
    push_neg at H
    have HV := hμ.2.2
    simp [H] at HV
  obtain ⟨j,hj⟩ := hne
  let M := ∑ i,μ i
  have hM : 0<M := Finset.sum_pos' (fun i _ => hμ.1 i)
    ⟨j,Finset.mem_univ j,lt_of_le_of_ne (hμ.1 j) (Ne.symm hj)⟩
  let w : Fin (n+1) → ℝ := fun i => μ i/M
  have hmass : (∑ i,w i)=1 := by
    simp only [w,← Finset.sum_div]
    exact div_self hM.ne'
  have hmean : (∑ i,(μ i:ℂ)*a i)=(M:ℂ)*complexCentroid a := by
    have H := hμ.2.1
    have hCM : (∑ i,(μ i:ℂ))=(M:ℂ) := by simp only [M,Complex.ofReal_sum]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hCM] at H
    exact sub_eq_zero.mp H
  have hw : BalancedWeights a (complexCentroid a) w := by
    refine ⟨fun i => div_nonneg (hμ.1 i) hM.le,hmass,?_⟩
    simp only [w,Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div,hmean]
    have hcM : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    field_simp [hcM]
  have hvar : rootLawVariance a w=1/M := by
    simp only [rootLawVariance,w,div_mul_eq_mul_div,← Finset.sum_div,hμ.2.2]
  have hcost : rootLawSquareCost a w=(∑ i,μ i*(complexEndpointCost a (a i))^2)/M := by
    simp only [rootLawSquareCost,w,div_mul_eq_mul_div,← Finset.sum_div]
  refine ⟨w,hw,by rw [hvar]; exact one_div_pos.mpr hM,?_⟩
  rw [hcost,hvar]
  field_simp [hM.ne']

theorem kappa_eq_normalized_lp {n : ℕ} (a : Fin (n+1) → ℂ) :
    kappa a=sInf {q : ℝ | ∃ μ : Fin (n+1) → ℝ,NormalizedRootWeights a μ ∧
      q=∑ i,μ i*(complexEndpointCost a (a i))^2} := by
  unfold kappa
  congr 1
  ext q
  constructor
  · rintro ⟨w,hw,hD,rfl⟩
    obtain ⟨hμ,hcost⟩ := normalized_weights_of_balanced a w hw hD
    exact ⟨_,hμ,hcost.symm⟩
  · rintro ⟨μ,hμ,rfl⟩
    obtain ⟨w,hw,hD,hcost⟩ := balanced_weights_of_normalized a μ hμ
    exact ⟨w,hw,hD,hcost.symm⟩

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem pair_linear_increment (y : (ℝ × ℂ) →ₗ[ℝ] ℝ) (u z : ℂ) :
    y (1,z)=y (1,u)+(z-u).re*y (0,1)+(z-u).im*y (0,Complex.I) := by
  have h : ((1:ℝ),z)=(1,u)+(z-u).re • (0,(1:ℂ))+(z-u).im • (0,Complex.I) := by
    apply Prod.ext
    · simp
    · change z=u+(z-u).re • (1:ℂ)+(z-u).im • Complex.I
      simp only [Complex.real_smul,mul_one]
      calc
        z = u+(z-u) := by ring
        _ = u+(((z-u).re:ℂ)+((z-u).im:ℂ)*Complex.I) :=
          congrArg (fun t : ℂ => u+t) (Complex.re_add_im (z-u)).symm
        _ = _ := by ring
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg y h

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem real_complex_linear_coordinates (y : (ℝ × ℂ) →ₗ[ℝ] ℝ) (t : ℝ) (z : ℂ) :
    y (t,z)=t*y (1,0)+z.re*y (0,1)+z.im*y (0,Complex.I) := by
  have H := pair_linear_increment y 0 z
  have hsplit : ((1:ℝ),z)=(1,0)+(0,z) := by ext <;> simp
  rw [hsplit,map_add] at H
  simp only [sub_zero] at H
  have hz : y (0,z)=z.re*y (0,1)+z.im*y (0,Complex.I) := by linarith
  have htz : (t,z)=t • ((1:ℝ),(0:ℂ))+(0,z) := by ext <;> simp
  rw [htz,map_add,map_smul,hz]
  simp only [smul_eq_mul]
  ring

theorem normalized_moment_lp {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℂ) (r c : ι → ℝ) (hd : ∑ i,d i=0) (hr : ∀ i,0<r i) :
    ∃ (p : ι → ℝ) (τ α β : ℝ),(∀ i,0 ≤ p i) ∧ (∑ i,p i*r i=1) ∧
      (∑ i,(p i:ℂ)*d i=0) ∧ Fintype.card {i : ι // p i ≠ 0} ≤ 3 ∧
      (∀ q : ι → ℝ,(∀ i,0 ≤ q i) → (∑ i,q i*r i=1) →
        (∑ i,(q i:ℂ)*d i=0) → (∑ i,p i*c i) ≤ ∑ i,q i*c i) ∧
      τ=(∑ i,p i*c i) ∧ ∀ i,τ*r i+α*(d i).re+β*(d i).im ≤ c i := by
  classical
  let A : (ι → ℝ) →ₗ[ℝ] (ℝ × ℂ) :=
    (costLinearMap r).prod ((LinearMap.snd ℝ ℝ ℂ).comp (balanceMap d))
  let p0 : ι → ℝ := fun _ => (∑ i,r i)⁻¹
  have hsumpos : 0 < ∑ i,r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have hpos (i : ι) : 0 < p0 i := inv_pos.mpr hsumpos
  have hA0 : A p0=(1,0) := by
    apply Prod.ext
    · change (∑ i,p0 i*r i)=1
      simp only [p0,← Finset.mul_sum,inv_mul_cancel₀ hsumpos.ne']
    · change (∑ i,(p0 i:ℂ)*d i)=0
      simp only [p0,← Finset.mul_sum,hd,mul_zero]
  have hbound : ∀ w : ι → ℝ,(∀ i,0 ≤ w i) → A w=(1,0) → ∀ i,w i ≤ 1/r i := by
    intro w hw hA i
    have hs : (∑ j,w j*r j)=1 := congrArg Prod.fst hA
    have H := Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hr j).le) (Finset.mem_univ i)
    rw [hs] at H
    exact (le_div_iff₀ (hr i)).2 H
  have hconv : Convex ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=(1,0)} := by
    intro p hp q hq s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hp.1 i)) (mul_nonneg ht (hq.1 i)),?_⟩
    simp only [map_add,map_smul,hp.2,hq.2,← add_smul,hst,one_smul]
  have hconc : ConcaveOn ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=(1,0)} (costLinearMap c) := by
    refine ⟨hconv,?_⟩
    intro p hp q hq s t hs ht hst
    simp only [map_add,map_smul,le_refl]
  obtain ⟨p,hp,hAp,hcard,hmin⟩ := bounded_fiber_concave_min_sparse A (1,0) (fun i => 1/r i)
    p0 ⟨fun i => (hpos i).le,hA0⟩ hbound (costLinearMap c)
    (costLinearMap c).continuous_of_finiteDimensional hconc
  obtain ⟨y,hy,hyle⟩ := finite_linear_duality_of_min A (costLinearMap c) (1,0) p p0 hp hAp hA0 hpos hmin
  have hdim : Module.finrank ℝ (ℝ × ℂ)=3 := by simp [Module.finrank_prod]
  refine ⟨p,y (1,0),y (0,1),y (0,Complex.I),hp,congrArg Prod.fst hAp,
    congrArg Prod.snd hAp,hdim ▸ hcard,?_,hy,?_⟩
  · intro q hq hqr hqd
    exact hmin q hq (by apply Prod.ext <;> assumption)
  · intro i
    let e : ι → ℝ := fun j => if j=i then 1 else 0
    have H := hyle e (fun j => by dsimp [e]; split_ifs <;> norm_num)
    have heA : A e=(r i,d i) := by
      apply Prod.ext
      · simp [A,costLinearMap,e,ite_mul]
      · change (∑ j,(e j:ℂ)*d j)=d i
        have hew (j : ι) : (e j:ℂ)=(if j=i then 1 else 0) := by
          dsimp [e]
          split_ifs <;> simp
        simp_rw [hew]
        simp
    have heC : costLinearMap c e=c i := by simp [costLinearMap,e,ite_mul]
    rw [heA,heC,real_complex_linear_coordinates] at H
    nlinarith

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem normalized_root_weak_dual {n : ℕ} (a : Fin (n+1) → ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : NormalizedRootWeights a μ) (τ α β : ℝ)
    (hdual : ∀ i,τ*‖a i-complexCentroid a‖^2+α*(a i-complexCentroid a).re+
      β*(a i-complexCentroid a).im ≤ (complexEndpointCost a (a i))^2) :
    τ ≤ ∑ i,μ i*(complexEndpointCost a (a i))^2 := by
  have hre : (∑ i,μ i*(a i-complexCentroid a).re)=0 := by
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re hμ.2.1
  have him : (∑ i,μ i*(a i-complexCentroid a).im)=0 := by
    simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.zero_im] using congrArg Complex.im hμ.2.1
  have he : (∑ i,μ i*(τ*‖a i-complexCentroid a‖^2+α*(a i-complexCentroid a).re+
      β*(a i-complexCentroid a).im))=τ := by
    calc
      _ = τ*(∑ i,μ i*‖a i-complexCentroid a‖^2)+
          α*(∑ i,μ i*(a i-complexCentroid a).re)+β*(∑ i,μ i*(a i-complexCentroid a).im) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = τ := by rw [hμ.2.2,hre,him]; ring
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+1))))
    (fun i _ => mul_le_mul_of_nonneg_left (hdual i) (hμ.1 i))
  rwa [he] at H

theorem kappa_three_slot_primal_dual (n : ℕ) (a : Fin (n+1) → ℂ)
    (hsource : ∃ i,a i ≠ complexCentroid a) :
    ∃ (μ : Fin (n+1) → ℝ) (α β : ℝ),NormalizedRootWeights a μ ∧
      Fintype.card {i : Fin (n+1) // μ i ≠ 0} ≤ 3 ∧
      (∑ i,μ i*(complexEndpointCost a (a i))^2)=kappa a ∧
      (∀ i,kappa a*‖a i-complexCentroid a‖^2+α*(a i-complexCentroid a).re+
        β*(a i-complexCentroid a).im ≤ (complexEndpointCost a (a i))^2) ∧
      ∀ τ A B : ℝ,(∀ i,τ*‖a i-complexCentroid a‖^2+A*(a i-complexCentroid a).re+
        B*(a i-complexCentroid a).im ≤ (complexEndpointCost a (a i))^2) → τ ≤ kappa a := by
  classical
  let d : Fin (n+1) → ℂ := fun i => a i-complexCentroid a
  let J := {i : Fin (n+1) // d i ≠ 0}
  obtain ⟨i,hi⟩ := hsource
  letI : Nonempty J := ⟨⟨i,sub_ne_zero.mpr hi⟩⟩
  have hsum : (∑ i,d i)=0 := by
    have hN : (n+1:ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    simp only [d,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,complexCentroid]
    push_cast
    field_simp [hN]
    ring
  have hsumJ : (∑ j : J,d j.val)=0 := by
    have H := Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
      (fun j : J => d j.val) d
      (by intro k hk; by_contra hd; exact hk ⟨⟨k,hd⟩,rfl⟩) (fun _ => rfl)
    exact H.trans hsum
  obtain ⟨p,τ,α,β,hp,hnorm,hmean,hcard,hmin,hτ,hdual⟩ := normalized_moment_lp
    (fun j : J => d j.val) (fun j : J => ‖d j.val‖^2)
    (fun j : J => (complexEndpointCost a (a j.val))^2) hsumJ
    (fun j : J => sq_pos_of_ne_zero (norm_ne_zero_iff.mpr j.property))
  let μ : Fin (n+1) → ℝ := fun i => if h : d i ≠ 0 then p ⟨i,h⟩ else 0
  have hpush (f : Fin (n+1) → ℝ) : (∑ i,μ i*f i)=∑ j : J,p j*f j.val := by
    symm
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro k hk
      have hd : ¬d k ≠ 0 := fun h => hk ⟨⟨k,h⟩,rfl⟩
      simp [μ,hd]
    · intro j
      simp [μ,j.property]
  have hpushC (f : Fin (n+1) → ℂ) : (∑ i,(μ i:ℂ)*f i)=∑ j : J,(p j:ℂ)*f j.val := by
    symm
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro k hk
      have hd : ¬d k ≠ 0 := fun h => hk ⟨⟨k,h⟩,rfl⟩
      simp [μ,hd]
    · intro j
      simp [μ,j.property]
  have hμ : NormalizedRootWeights a μ := by
    refine ⟨?_,?_,?_⟩
    · intro i
      by_cases hd : d i ≠ 0
      · simpa only [μ,dif_pos hd] using hp ⟨i,hd⟩
      · simp only [μ,dif_neg hd]
        exact le_rfl
    · exact (hpushC d).trans hmean
    · exact (hpush (fun i => ‖d i‖^2)).trans hnorm
  have hμsupport (j : {i : Fin (n+1) // μ i ≠ 0}) : d j.val ≠ 0 := by
    by_contra hd
    exact j.property (by simp [μ,hd])
  let lift : {i : Fin (n+1) // μ i ≠ 0} → {j : J // p j ≠ 0} := fun i =>
    ⟨⟨i.val,hμsupport i⟩,by simpa only [μ,dif_pos (hμsupport i)] using i.property⟩
  have hlift : Function.Injective lift := by
    intro i j H
    apply Subtype.ext
    exact congrArg (fun k : {j : J // p j ≠ 0} => k.val.val) H
  have hμcard : Fintype.card {i : Fin (n+1) // μ i ≠ 0} ≤ 3 :=
    (Fintype.card_le_of_injective lift hlift).trans hcard
  have hdualFull : ∀ i,τ*‖a i-complexCentroid a‖^2+α*(a i-complexCentroid a).re+
      β*(a i-complexCentroid a).im ≤ (complexEndpointCost a (a i))^2 := by
    intro i
    by_cases hd : d i ≠ 0
    · exact hdual ⟨i,hd⟩
    · have hz : a i-complexCentroid a=0 := by simpa only [d] using not_not.mp hd
      simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Complex.zero_re,Complex.zero_im,zero_add]
      exact sq_nonneg _
  have hvalue : τ=(∑ i,μ i*(complexEndpointCost a (a i))^2) :=
    hτ.trans (hpush (fun i => (complexEndpointCost a (a i))^2)).symm
  have hleast : IsLeast {q : ℝ | ∃ ν : Fin (n+1) → ℝ,NormalizedRootWeights a ν ∧
      q=∑ i,ν i*(complexEndpointCost a (a i))^2} τ := by
    refine ⟨⟨μ,hμ,hvalue⟩,?_⟩
    rintro q ⟨ν,hν,rfl⟩
    exact normalized_root_weak_dual a ν hν τ α β hdualFull
  have hkappa : kappa a=τ := (kappa_eq_normalized_lp a).trans hleast.csInf_eq
  refine ⟨μ,α,β,hμ,hμcard,hvalue.symm.trans hkappa.symm,?_,?_⟩
  · simpa only [hkappa] using hdualFull
  · intro t A B hOther
    exact (normalized_root_weak_dual a μ hμ t A B hOther).trans_eq (hvalue.symm.trans hkappa.symm)

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainPrivate DerivativeChainContinuation DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem chainCost_ge_endpoint {n : ℕ} (z : Fin (n+1) → ℂ) :
    ‖z (Fin.last n)-z 0‖ ≤ chainCost z := by
  induction n with
  | zero => simp [chainCost]
  | succ n ih =>
    have H := ih (Fin.init z)
    change ‖(Fin.init z) (Fin.last n)-z 0‖ ≤ chainCost (Fin.init z) at H
    have ht := norm_sub_le_norm_sub_add_norm_sub (z (Fin.last (n+1)))
      ((Fin.init z) (Fin.last n)) (z 0)
    have hc : chainCost z=chainCost (Fin.init z)+
        ‖z (Fin.last (n+1))-(Fin.init z) (Fin.last n)‖ := by
      conv_lhs => rw [← Fin.snoc_init_self z]
      rw [complex_chainCost_snoc]
    rw [hc]
    linarith

theorem source_endpoint_cost_ge_radius {n : ℕ} (a : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    ‖a j-complexCentroid a‖ ≤ complexEndpointCost a (a j) := by
  obtain ⟨z,hactual,hend,hcost⟩ := complexEndpointCost_attained a (a j)
    (DerivativeChainPhaseLock.actual_chain_at_source_slot a j)
  have hstart : z 0=complexCentroid a := linear_row_root_eq_centroid a (z 0)
    (by simpa only [Fin.val_zero,zero_add] using hactual 0)
  have H := chainCost_ge_endpoint z
  rwa [hend,hstart,hcost] at H

theorem root_square_cost_ge_variance {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : ∀ i,0 ≤ w i) : rootLawVariance a w ≤ rootLawSquareCost a w := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (endpoint_cost_nonneg a (a i))).2 (source_endpoint_cost_ge_radius a i)) (hw i)

theorem kappa_ge_one_of_noncollapsed (n : ℕ) (a : Fin (n+1) → ℂ)
    (hsource : ∃ i,a i ≠ complexCentroid a) : 1 ≤ kappa a := by
  obtain ⟨μ,α,β,hμ,hcard,hvalue,hdual,hmax⟩ := kappa_three_slot_primal_dual n a hsource
  have H := root_square_cost_ge_variance a μ hμ.1
  change (∑ i,μ i*‖a i-complexCentroid a‖^2) ≤ ∑ i,μ i*(complexEndpointCost a (a i))^2 at H
  rwa [hμ.2.2,hvalue] at H

theorem bellmanValue_one_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) : 0 ≤ bellmanValue a 1 := by
  unfold bellmanValue
  apply Real.sInf_nonneg
  rintro q ⟨w,hw,rfl⟩
  simpa only [one_mul] using sub_nonneg.mpr (root_square_cost_ge_variance a w hw.1)

theorem bellmanValue_one_eq_zero_of_history_law {n : ℕ} {a : Fin (n+1) → ℂ} {u : ℂ}
    {κ : Type*} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ)
    (hcost : L.meanSquareCost ≤ L.endpointVariance) : bellmanValue a 1=0 := by
  apply le_antisymm _ (bellmanValue_one_nonneg a)
  exact bellmanValue_nonpos_of_history_law L 1 (by simpa only [one_mul] using hcost)

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

def repeatedQuotient (k : ℕ) : ℝ[X] := (X-1)^(2*k)

theorem repeated_positive_quotient (k : ℕ) : PositiveQuotient (repeatedQuotient k) := by
  have hne : (X-1 : ℝ[X]) ≠ 0 := by simpa only [C_1] using X_sub_C_ne_zero (1:ℝ)
  refine ⟨pow_ne_zero _ hne,?_,?_⟩
  · simpa only [repeatedQuotient,C_1] using (Splits.X_sub_C (1:ℝ)).pow (2*k)
  · intro x hx
    have h := (mem_roots (pow_ne_zero (2*k) hne)).mp hx
    have hz : (x-1)^(2*k)=0 := by simpa [repeatedQuotient] using h
    have he : x=1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    rw [he]
    norm_num

theorem repeated_quotient_degree (k : ℕ) : (repeatedQuotient k).natDegree=2*k := by
  rw [repeatedQuotient,natDegree_pow]
  have h : (X-1 : ℝ[X]).natDegree=1 := by simpa only [C_1] using natDegree_X_sub_C (1:ℝ)
  rw [h]
  omega

theorem repeated_spoke (k : ℕ) : repeatedPolynomial k=spokePoly 2 0 (repeatedQuotient k) := by
  simp [repeatedPolynomial,spokePoly,repeatedQuotient]

theorem repeated_root_values (k : ℕ) (z : ℂ) (hz : (repeatedPolynomial k).eval z=0) :
    z=1 ∨ z= -1 := by
  have h : (z^2-1)^(2*k)=0 := by simpa [repeatedPolynomial] using hz
  have hb : z^2-1=0 := eq_zero_of_pow_eq_zero h
  have hf : (z-1)*(z+1)=0 := by calc
    _ = z^2-1 := by ring
    _ = 0 := hb
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem repeated_slot_values {n : ℕ} (k : ℕ) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) (i : Fin (n+1)) : a i=1 ∨ a i= -1 := by
  apply repeated_root_values k
  rw [← hp]
  simp only [fromRoots,eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem repeated_slot_norm {n : ℕ} (k : ℕ) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) (i : Fin (n+1)) : ‖a i‖=1 := by
  rcases repeated_slot_values k a hp i with h | h <;> simp [h]

theorem repeated_centroid {n : ℕ} (k : ℕ) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) : complexCentroid a=0 := by
  have hsum : (fromRoots a).roots.sum=∑ i,a i := by
    rw [fromRoots,roots_prod (fun i => X-C (a i)) Finset.univ
      (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (a i)))]
    simp only [roots_X_sub_C,Multiset.bind_singleton]
    rfl
  have he : (X^2-1 : ℂ[X])=(X-C (1:ℂ))*(X-C (-1:ℂ)) := by simp only [C_1,C_neg]; ring
  have hb : (X^2-1 : ℂ[X]).roots=({1}:Multiset ℂ)+{-1} := by
    rw [he,roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))),roots_X_sub_C,roots_X_sub_C]
  have hz : (∑ i,a i)=0 := by
    rw [← hsum,hp,repeatedPolynomial,roots_pow,hb,Multiset.sum_nsmul]
    norm_num
  simp [complexCentroid,hz]

theorem repeated_chain_length_lower {n : ℕ} (k : ℕ) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) (z : Fin (n+1) → ℂ) (hz : IsChain a z) :
    1 ≤ chainCost z := by
  have hstart := linear_row_root_eq_centroid a (z 0) (by simpa using hz 0)
  rw [repeated_centroid k a hp] at hstart
  obtain ⟨j,hj⟩ := chain_endpoint_slot a z hz
  have h := chainCost_ge_endpoint z
  rw [hj,hstart,sub_zero,repeated_slot_norm k a hp j] at h
  exact h

theorem monic_source_slots (p : ℂ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ (n : ℕ) (a : Fin (n+1) → ℂ),n+1=p.natDegree ∧ fromRoots a=p := by
  classical
  let n := p.natDegree-1
  have hlen : n+1=Fintype.card p.roots := by
    rw [Multiset.card_coe,← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    dsimp [n]
    omega
  let e : Fin (n+1) ≃ p.roots := Fintype.equivOfCardEq (by simpa using hlen)
  let a : Fin (n+1) → ℂ := fun i => (e i:ℂ)
  refine ⟨n,a,by dsimp [n]; omega,?_⟩
  have he : (∏ i : Fin (n+1), (X-C (a i)))=∏ j : p.roots,(X-C (j:ℂ)) :=
    Equiv.prod_comp e (fun j : p.roots => X-C (j:ℂ))
  have hs : (∏ j : p.roots,(X-C (j:ℂ)))=(p.roots.map (fun z => X-C z)).prod := by
    exact congrArg Multiset.prod (Multiset.map_univ p.roots (fun z : ℂ => (X-C z : ℂ[X])))
  change (∏ i,(X-C (a i)))=p
  rw [he,hs]
  exact ((IsAlgClosed.splits p).eq_prod_roots_of_monic hp).symm

end
end DerivativeChainRepeatedTwoPoint

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws DerivativeChainFiniteHistory
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

theorem repeated_geodesic_pair {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) :
    ∃ z : Fin (n+1) → ℂ,IsGreedyChain a z ∧ IsGreedyChain a (fun i => -z i) ∧
      z 0=0 ∧ chainCost z=1 ∧ chainCost (fun i => -z i)=1 ∧
      ‖z (Fin.last n)‖=1 ∧
      (∀ j<n,‖complexHistoryOf z (j+1)-complexHistoryOf z j‖=
        ‖complexHistoryOf z (j+1)‖-‖complexHistoryOf z j‖) := by
  have hsp : fromRoots a=spokePoly 2 0 (repeatedQuotient k) := hp.trans (repeated_spoke k)
  have hQ := repeated_positive_quotient k
  have hQdeg : 0<(repeatedQuotient k).natDegree := by rw [repeated_quotient_degree]; omega
  obtain ⟨z,hz⟩ := actual_greedy_chain_exists n a
  obtain ⟨hsteps,hcost,hmax,hphase⟩ := positive_actual_greedy_geodesic a z 2 0
    (repeatedQuotient k) (by decide) hQ hQdeg hsp hz
  have hneg : IsGreedyChain a (fun i => -z i) := by
    simpa only [neg_one_mul] using positive_greedy_rotation a z 2 0 (repeatedQuotient k)
      (by decide) hsp hz (-1) (by norm_num)
  have hstart := linear_row_root_eq_centroid a (z 0) (by simpa using hz.1 0)
  rw [repeated_centroid k a hp] at hstart
  obtain ⟨j,hj⟩ := chain_endpoint_slot a z hz.1
  have hnorm : ‖z (Fin.last n)‖=1 := by rw [hj,repeated_slot_norm k a hp j]
  have hcz : chainCost z=1 := hcost.trans hnorm
  have hcn : chainCost (fun i => -z i)=1 := by
    have H := chainCost_affine z 0 (-1:ℂ)
    simpa only [zero_add,neg_one_mul,norm_neg,norm_one,one_mul,hcz] using H
  exact ⟨z,hz,hneg,hstart,hcz,hcn,hnorm,hsteps⟩

theorem repeated_balanced_packet {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) :
    ∃ L : FiniteBalancedHistoryLaw a 0 (Fin 2),
      (∀ i,L.weights i=1/2) ∧ (∀ i,chainCost (L.paths i)=1) ∧
      L.endpointVariance=1 ∧ L.meanSquareCost=1 := by
  obtain ⟨z,hz,hn,hstart,hcz,hcn,hnorm,hsteps⟩ := repeated_geodesic_pair k hk a hp
  let zz : Fin (n+1) → ℂ := fun i => -z i
  let L : FiniteBalancedHistoryLaw a 0 (Fin 2) := {
    weights := fun _ => 1/2
    nonneg := by intro i; norm_num
    total := by norm_num
    paths := ![z,zz]
    actual := by intro i; fin_cases i; exact hz.1; exact hn.1
    start := by
      intro i
      fin_cases i
      · exact hstart
      · change -z 0=0
        rw [hstart,neg_zero]
    balanced := by norm_num [Fin.sum_univ_succ,zz] }
  have hw (i : Fin 2) : L.weights i=1/2 := rfl
  have hc (i : Fin 2) : chainCost (L.paths i)=1 := by
    fin_cases i
    · exact hcz
    · exact hcn
  have hv : L.endpointVariance=1 := by
    change (∑ i : Fin 2,(1/2:ℝ)*‖(![z,zz] i) (Fin.last n)-0‖^2)=1
    norm_num [Fin.sum_univ_succ,zz,hnorm]
  have hb : L.meanSquareCost=1 := by
    change (∑ i,L.weights i*chainCost (L.paths i)^2)=1
    simp_rw [hw,hc]
    norm_num
  exact ⟨L,hw,hc,hv,hb⟩

theorem repeated_endpoint_cost_one {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) : ∀ i,complexEndpointCost a (a i)=1 := by
  obtain ⟨z,hz,hn,hstart,hcz,hcn,hnorm,hsteps⟩ := repeated_geodesic_pair k hk a hp
  obtain ⟨j,hj⟩ := chain_endpoint_slot a z hz.1
  have hv := repeated_slot_values k a hp j
  intro i
  have hi := repeated_slot_values k a hp i
  have he : a i=z (Fin.last n) ∨ a i= -z (Fin.last n) := by
    rw [hj]
    rcases hv with hv | hv <;> rcases hi with hi | hi <;> simp [hv,hi]
  have hupper : complexEndpointCost a (a i) ≤ 1 := by
    rcases he with h | h
    · have H := endpoint_cost_le_chain a z hz.1
      simpa only [← h,hcz] using H
    · have H := endpoint_cost_le_chain a (fun i => -z i) hn.1
      simpa only [← h,hcn] using H
  have hlower := source_endpoint_cost_ge_radius a i
  rw [repeated_centroid k a hp,sub_zero,repeated_slot_norm k a hp i] at hlower
  exact le_antisymm hupper hlower

theorem repeated_bellman_one_zero {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) : bellmanValue a 1=0 := by
  obtain ⟨L,hw,hcost,hvar,hmean⟩ := repeated_balanced_packet k hk a hp
  apply bellmanValue_one_eq_zero_of_history_law L
  rw [hmean,hvar]

theorem repeated_kappa_one {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) : kappa a=1 := by
  obtain ⟨L,hw,hcost,hvar,hmean⟩ := repeated_balanced_packet k hk a hp
  have hu : kappa a ≤ 1 := kappa_le_of_history_law L (by rw [hvar]; norm_num) 1 (by rw [hmean,hvar]; norm_num)
  have hsource : ∃ i,a i ≠ complexCentroid a := by
    refine ⟨0,?_⟩
    intro he
    have H := repeated_slot_norm k a hp 0
    rw [he,repeated_centroid k a hp,norm_zero] at H
    norm_num at H
  exact le_antisymm hu (kappa_ge_one_of_noncollapsed n a hsource)

theorem repeated_uniform_squared_ratio_one {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) : uniformComplexTransportRatio a=1 := by
  simp only [uniformComplexTransportRatio,repeated_endpoint_cost_one k hk a hp,
    repeated_centroid k a hp,sub_zero,repeated_slot_norm k a hp,one_pow,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

end
end DerivativeChainRepeatedTwoPoint

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

theorem repeated_interior_radius (k j : ℕ) (_hk : 1 ≤ k) (hj0 : k ≤ j) (hj1 : j < 2*k) :
    (1/4:ℝ) ≤ coefficientRadius (repeatedPolynomial k) (2*j) := by
  have hj : j ≤ 2*k := by omega
  have hpos : 0 < ((4*k).choose (2*j):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2*j ≤ 4*k)
  have hnum : (1:ℝ) ≤ (2*k).choose j := by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.choose_pos hj))
  have hden0 : (((4*k).choose (2*j)):ℝ) ≤ (2:ℝ)^(4*k) := by exact_mod_cast Nat.choose_le_two_pow (4*k) (2*j)
  have hden : (((4*k).choose (2*j)):ℝ) ≤ (4:ℝ)^(2*j) := by
    apply hden0.trans
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    omega
  have hbase : (1/4:ℝ)^(2*j) ≤ ((2*k).choose j:ℝ)/((4*k).choose (2*j):ℝ) := by
    apply (le_div_iff₀ hpos).2
    calc
      _ ≤ (1/4:ℝ)^(2*j)*(4:ℝ)^(2*j) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
      _ ≤ _ := hnum
  have hn : 2*j ≠ 0 := by omega
  have hratio : 0 ≤ ((2*k).choose j:ℝ)/((4*k).choose (2*j):ℝ) := by positivity
  have hpow : (coefficientRadius (repeatedPolynomial k) (2*j))^(2*j)=
      ((2*k).choose j:ℝ)/((4*k).choose (2*j):ℝ) := by
    rw [coefficientRadius,repeated_degree,repeated_coefficient_norm k j hj]
    exact Real.rpow_inv_natCast_pow hratio hn
  apply le_of_pow_le_pow_left₀ hn (coefficientRadius_nonneg _ _)
  rw [hpow]
  exact hbase

theorem repeated_coefficient_majorant (k : ℕ) (hk : 1 ≤ k) :
    1+((repeatedPolynomial k).natDegree:ℝ)/8 ≤ coefficientMajorant (repeatedPolynomial k) := by
  classical
  let J := Finset.Ico k (2*k)
  let I := J.image (fun j => 2*j)
  have hsub : I ⊆ Finset.Icc 2 (4*k-1) := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hj' := Finset.mem_Ico.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hsum : (k:ℝ)/4 ≤ ∑ m∈Finset.Icc 2 (4*k-1),coefficientRadius (repeatedPolynomial k) m := by
    calc
      _ = ∑ j∈J,(1/4:ℝ) := by
        simp only [J,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*k-k=k by omega]
        push_cast
        ring
      _ ≤ ∑ j∈J,coefficientRadius (repeatedPolynomial k) (2*j) := by
        apply Finset.sum_le_sum
        intro j hj
        have H := Finset.mem_Ico.mp hj
        exact repeated_interior_radius k j hk H.1 H.2
      _ = ∑ m∈I,coefficientRadius (repeatedPolynomial k) m := by
        dsimp only [I]
        rw [Finset.sum_image]
        intro i hi j hj he
        change 2*i=2*j at he
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi hnot => coefficientRadius_nonneg _ _)
  rw [coefficientMajorant,repeated_final_radius,repeated_degree]
  push_cast
  nlinarith

end
end DerivativeChainRepeatedTwoPoint

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem finite_variance_disk {ι : Type} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1)
    (u o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hm : ∑ i,(w i:ℂ)*z i=u)
    (hz : ∀ i,‖z i-o‖ ≤ R) :
    (∑ i,w i*‖z i-u‖^2) ≤ R^2-‖u-o‖^2 := by
  have hv := finite_weighted_variance w z u o hs hm
  have hb : (∑ i,w i*‖z i-o‖^2) ≤ R^2 := by
    calc
      _ ≤ ∑ i,w i*R^2 := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hR).2 (hz i)) (hw i))
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
  linarith

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
open DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
noncomputable section

theorem sqrt_suffix_merge (h x y : ℝ) (hh : 0 ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (h*x)+Real.sqrt y ≤ Real.sqrt ((h+1)*(x+y)) := by
  have H := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 2))
    (f := ![h,1]) (g := ![x,y])
    (by intro i; fin_cases i <;> simp [hh]) (by intro i; fin_cases i <;> simp [hx,hy])
  simpa [Fin.sum_univ_two,← Real.sqrt_mul hh,← Real.sqrt_mul (by positivity : 0 ≤ h+1)] using H

theorem actual_tower_prefix_extension (r : ComplexRootRows) (m h : ℕ)
    (hstep : ∀ k < m+h,UniformPolynomialStep r k) (u : ℂ)
    {κ : Type} [Fintype κ] (L : FiniteBalancedHistoryLaw (r m) u κ) :
    ∃ (κ' : Type) (inst : Fintype κ'),∃ M : @FiniteBalancedHistoryLaw (m+h) (r (m+h)) u κ' inst,
      L.endpointVariance ≤ M.endpointVariance ∧
      Real.sqrt M.meanSquareCost ≤ Real.sqrt L.meanSquareCost+
        Real.sqrt ((h:ℝ)*(M.endpointVariance-L.endpointVariance)) := by
  induction h with
  | zero =>
    refine ⟨κ,inferInstance,L,le_rfl,?_⟩
    simp
  | succ h ih =>
    obtain ⟨κ',inst,M,hvarM,hcostM⟩ := ih (fun k hk => hstep k (by omega))
    letI : Fintype κ' := inst
    have hder : (fromRoots (r (m+h+1))).derivative=C (((m+h:ℕ):ℂ)+2)*fromRoots (r (m+h)) := by
      simpa only [fromRoots,complexRowProduct] using (hstep (m+h) (by omega)).1
    obtain ⟨N,hweights,hpaths,hvarN,henergy,hcostN⟩ := root_probability_extension
      (r (m+h+1)) (r (m+h)) u hder M
    have he0 : 0 ≤ edgeSquareEnergy (r (m+h+1)) M (rootKernel (r (m+h+1)) M) := by
      unfold edgeSquareEnergy
      apply Finset.sum_nonneg
      intro ij _
      exact mul_nonneg (mul_nonneg (M.nonneg ij.1)
        (DerivativeChain.rootProbability_nonneg _ _ _)) (sq_nonneg _)
    have hgain : M.endpointVariance ≤ N.endpointVariance := by rw [henergy] at he0; linarith
    refine ⟨κ' × (fromRoots (r (m+h+1))).roots.toFinset,inferInstance,N,hvarM.trans hgain,?_⟩
    have H := sqrt_suffix_merge (h:ℝ) (M.endpointVariance-L.endpointVariance)
      (N.endpointVariance-M.endpointVariance) (by positivity) (sub_nonneg.mpr hvarM) (sub_nonneg.mpr hgain)
    have hadd : (M.endpointVariance-L.endpointVariance)+(N.endpointVariance-M.endpointVariance)=
      N.endpointVariance-L.endpointVariance := by ring
    rw [hadd] at H
    push_cast
    linarith

theorem actual_tower_retained_prefix_path (r : ComplexRootRows) (m h : ℕ)
    (hstep : ∀ k < m+h,UniformPolynomialStep r k) (u o : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ j,‖r (m+h) j-o‖ ≤ R)
    {κ : Type} [Fintype κ] (L : FiniteBalancedHistoryLaw (r m) u κ) :
    ∃ z : Fin (m+h+1) → ℂ,IsChain (r (m+h)) z ∧
      chainCost z ≤ Real.sqrt L.meanSquareCost+
        Real.sqrt ((h:ℝ)*(R^2-‖u-o‖^2-L.endpointVariance)) := by
  obtain ⟨κ',inst,M,hvar,hcost⟩ := actual_tower_prefix_extension r m h hstep u L
  letI : Fintype κ' := inst
  have hMdisk (i : κ') : ‖M.paths i (Fin.last (m+h))-o‖ ≤ R := by
    obtain ⟨j,hj⟩ := chain_endpoint_slot (r (m+h)) (M.paths i) (M.actual i)
    rw [hj]
    exact ha j
  have hbudget : M.endpointVariance ≤ R^2-‖u-o‖^2 :=
    finite_variance_disk M.weights (fun i => M.paths i (Fin.last (m+h))) M.nonneg M.total
      u o R hR M.balanced hMdisk
  obtain ⟨i,hi⟩ := finite_weighted_exists_le_mean M.weights (fun i => (chainCost (M.paths i))^2)
    M.nonneg M.total
  have hchoose : chainCost (M.paths i) ≤ Real.sqrt M.meanSquareCost := Real.le_sqrt_of_sq_le hi
  have hrad : Real.sqrt ((h:ℝ)*(M.endpointVariance-L.endpointVariance)) ≤
      Real.sqrt ((h:ℝ)*(R^2-‖u-o‖^2-L.endpointVariance)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right hbudget _) (by positivity))
  exact ⟨M.paths i,M.actual i,hchoose.trans (hcost.trans (add_le_add (le_refl _) hrad))⟩


end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

theorem usefulPrefixValues_nonempty (r : ComplexRootRows) (n : ℕ) (o : ℂ) (R : ℝ) :
    (usefulPrefixValues r n o R).Nonempty := by
  let w : Fin (n+1) → ℝ := fun _ => (n+1:ℝ)⁻¹
  exact ⟨usefulPrefixObjective r n o R n w,Fin.last n,w,uniform_balanced_weights (r n),rfl⟩

theorem usefulPrefixValues_nonneg (r : ComplexRootRows) (n : ℕ) (o : ℂ) (R : ℝ)
    (b : ℝ) (hb : b ∈ usefulPrefixValues r n o R) : 0 ≤ b := by
  obtain ⟨m,w,hw,rfl⟩ := hb
  unfold usefulPrefixObjective retainedPrefixObjective
  positivity

theorem usefulPrefixValue_le_candidate (r : ComplexRootRows) (n : ℕ) (o : ℂ) (R : ℝ)
    (b : ℝ) (hb : b ∈ usefulPrefixValues r n o R) : usefulPrefixValue r n o R ≤ b := by
  apply csInf_le _ hb
  exact ⟨0,fun x hx => usefulPrefixValues_nonneg r n o R x hx⟩

theorem usefulPrefixCandidate_path (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,UniformPolynomialStep r k) (o : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ i,‖r n i-o‖ ≤ R)
    (b : ℝ) (hb : b ∈ usefulPrefixValues r n o R) :
    ∃ z : Fin (n+1) → ℂ,IsChain (r n) z ∧ chainCost z ≤ b := by
  obtain ⟨⟨m,hm⟩,w,hw,rfl⟩ := hb
  have hmle : m ≤ n := by omega
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hmle
  have hc : complexCentroid (r m)=complexCentroid (r (m+h)) := by
    rw [uniform_row_centroid r (m+h) hstep m (by omega),
      uniform_row_centroid r (m+h) hstep (m+h) le_rfl]
  have hw' : BalancedWeights (r m) (complexCentroid (r m)) w := by rwa [hc]
  obtain ⟨L,hweights,hend,hcost,hLcost,hLvar⟩ := balanced_endpoint_minimizing_packet (r m) w hw'
  have H := actual_tower_retained_prefix_path r m h hstep (complexCentroid (r m)) o R hR ha L
  simpa only [hLcost,hLvar,hc,usefulPrefixObjective,rootLawSquareCost,
    rootLawVariance,retainedPrefixObjective,Nat.add_sub_cancel_left] using H

theorem usefulPrefixValue_ge_history_lower (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,UniformPolynomialStep r k) (o : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ i,‖r n i-o‖ ≤ R) (L : ℝ)
    (hlower : ∀ z : Fin (n+1) → ℂ,IsChain (r n) z → L ≤ chainCost z) :
    L ≤ usefulPrefixValue r n o R := by
  apply le_csInf (usefulPrefixValues_nonempty r n o R)
  intro b hb
  obtain ⟨z,hz,hcost⟩ := usefulPrefixCandidate_path r n hstep o R hR ha b hb
  exact (hlower z hz).trans hcost

theorem usefulPrefixValue_source_cost_one (r : ComplexRootRows) (n : ℕ) (o : ℂ) (R : ℝ)
    (hc : ∀ i,complexEndpointCost (r n) (r n i)=1) : usefulPrefixValue r n o R ≤ 1 := by
  let w : Fin (n+1) → ℝ := fun _ => (n+1:ℝ)⁻¹
  have hws : (∑ i,w i)=1 := (uniform_balanced_weights (r n)).2.1
  have hobj : usefulPrefixObjective r n o R n w=1 := by
    simp only [usefulPrefixObjective,retainedPrefixObjective,hc,one_pow,mul_one,Nat.sub_self,
      Nat.cast_zero,zero_mul,Real.sqrt_zero,add_zero,hws,Real.sqrt_one]
  apply usefulPrefixValue_le_candidate r n o R 1
  exact ⟨Fin.last n,w,uniform_balanced_weights (r n),hobj.symm⟩

end
end DerivativeChainRepeatedTwoPoint

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

theorem repeated_useful_prefix_one {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (a : Fin (n+1) → ℂ)
    (hp : fromRoots a=repeatedPolynomial k) (r : ComplexRootRows)
    (htop : r n=a) (hstep : ∀ j<n,UniformPolynomialStep r j) :
    usefulPrefixValue r n 0 1=1 := by
  apply le_antisymm
  · apply usefulPrefixValue_source_cost_one
    intro i
    rw [htop]
    exact repeated_endpoint_cost_one k hk a hp i
  · apply usefulPrefixValue_ge_history_lower r n hstep 0 1 (by norm_num)
    · intro i
      rw [htop,sub_zero,repeated_slot_norm k a hp i]
    · intro z hz
      rw [htop] at hz
      exact repeated_chain_length_lower k a hp z hz

theorem actual_repeated_two_point_contrast (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (a : Fin (n+1) → ℂ) (r : ComplexRootRows),
      n+1=4*k ∧ fromRoots a=repeatedPolynomial k ∧ r n=a ∧
      (∀ j<n,UniformPolynomialStep r j) ∧
      bellmanValue a 1=0 ∧ kappa a=1 ∧
      uniformComplexTransportRatio a=1 ∧ usefulPrefixValue r n 0 1=1 ∧
      1+((n+1:ℕ):ℝ)/8 ≤ coefficientMajorant (fromRoots a) := by
  obtain ⟨n,a,hdegree,hp⟩ := monic_source_slots (repeatedPolynomial k) (repeated_monic k)
    (by rw [repeated_degree]; omega)
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  have hn : n+1=4*k := by rwa [repeated_degree] at hdegree
  refine ⟨n,a,r,hn,hp,htop,hstep,repeated_bellman_one_zero k hk a hp,
    repeated_kappa_one k hk a hp,repeated_uniform_squared_ratio_one k hk a hp,
    repeated_useful_prefix_one k hk a hp r htop hstep,?_⟩
  have H := repeated_coefficient_majorant k hk
  rw [← hp] at H
  simpa only [actual_complex_source_natDegree] using H

end
end DerivativeChainRepeatedTwoPoint

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
open DerivativeChainRepeatedTwoPoint

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (a : Fin (n+1) → ℂ) (r : ComplexRootRows),
      n+1=4*k ∧ fromRoots a=repeatedPolynomial k ∧ r n=a ∧
      (∀ j<n,UniformPolynomialStep r j) ∧
      bellmanValue a 1=0 ∧ kappa a=1 ∧
      uniformComplexTransportRatio a=1 ∧ usefulPrefixValue r n 0 1=1 ∧
      1+((n+1:ℕ):ℝ)/8 ≤ coefficientMajorant (fromRoots a) := by
  exact DerivativeChainRepeatedTwoPoint.actual_repeated_two_point_contrast k hk
