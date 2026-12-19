-- Prove2me | solution 1 for DerivativeChainPrefixLaws.centeredMomentMatrix_det_pair_sum
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:43:32.005857+00:00
-- url     : https://prove2.me/submissions/a67016ee-f709-4601-908a-d4bdb5216006

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section





theorem finite_planar_gram_det {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) :
    (∑ i,w i*x i^2)*(∑ i,w i*y i^2)-(∑ i,w i*x i*y i)^2=
      (∑ i,∑ j,w i*w j*(x i*y j-y i*x j)^2)/2 := by
  have hs : (∑ i,∑ j,w i*w j*(y i*x j)^2)=∑ i,∑ j,w i*w j*(x i*y j)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he : (∑ i,∑ j,w i*w j*(x i*y j-y i*x j)^2)=
      (∑ i,∑ j,w i*w j*(x i*y j)^2)+(∑ i,∑ j,w i*w j*(y i*x j)^2)-
      2*(∑ i,∑ j,(w i*x i*y i)*(w j*x j*y j)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,hs]
  have hp : (∑ i,w i*x i^2)*(∑ i,w i*y i^2)=∑ i,∑ j,w i*w j*(x i*y j)^2 := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← hp,← Finset.sum_mul_sum,← pow_two]
  ring



end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix
open DerivativeChainPrefixLaws








theorem solution {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    (_root_.DerivativeChainPrefixLaws.centeredMomentMatrix w z u).det=
      (∑ i,∑ j,w i*w j*((z i-u).re*(z j-u).im-(z i-u).im*(z j-u).re)^2)/2 := by
  rw [← _root_.DerivativeChainPrefixLaws.finite_planar_gram_det w (fun i => (z i-u).re) (fun i => (z i-u).im)]
  simp [_root_.DerivativeChainPrefixLaws.centeredMomentMatrix,Matrix.det_fin_two,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,_root_.DerivativeChainPrefixLaws.planarVector,smul_eq_mul,pow_two,mul_assoc,mul_comm]
