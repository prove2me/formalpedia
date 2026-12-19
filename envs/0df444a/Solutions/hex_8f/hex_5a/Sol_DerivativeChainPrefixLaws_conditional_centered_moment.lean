-- Prove2me | solution 1 for DerivativeChainPrefixLaws.conditional_centered_moment
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:53:59.907813+00:00
-- url     : https://prove2.me/submissions/3ac5e606-e66a-47a8-a852-cc5bb3697151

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
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section







theorem planarVector_sub (z u : ℂ) : planarVector (z-u)=planarVector z-planarVector u := by
  ext i
  fin_cases i <;> rfl



theorem finite_mixed_centering {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a b : ι → ℝ) (x y u v : ℝ)
    (hs : ∑ i,w i=1) (ha : ∑ i,w i*a i=x) (hb : ∑ i,w i*b i=y) :
    (∑ i,w i*((a i-u)*(b i-v)))=
      (x-u)*(y-v)+(∑ i,w i*((a i-x)*(b i-y))) := by
  have he : (∑ i,w i*((a i-u)*(b i-v)))=
      (∑ i,w i*((a i-x)*(b i-y)))+(x-u)*(∑ i,w i*b i)+
        (y-v)*(∑ i,w i*a i)+(u*v-x*y)*(∑ i,w i) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,ha,hb,hs]
  ring









end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
open DerivativeChainPrefixLaws














theorem solution {κ : Type*} [Fintype κ]
    (K : κ → ℝ) (y : κ → ℂ) (x u : ℂ)
    (hs : ∑ j,K j=1) (hm : ∑ j,(K j:ℂ)*y j=x) :
    _root_.DerivativeChainPrefixLaws.centeredMomentMatrix K y u=
      vecMulVec (_root_.DerivativeChainPrefixLaws.planarVector (x-u)) (_root_.DerivativeChainPrefixLaws.planarVector (x-u))+_root_.DerivativeChainPrefixLaws.centeredMomentMatrix K y x := by
  have hre : (∑ j,K j*(y j).re)=x.re := by
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using congrArg Complex.re hm
  have him : (∑ j,K j*(y j).im)=x.im := by
    simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero] using congrArg Complex.im hm
  have hcoord (p : Fin 2) : (∑ j,K j*_root_.DerivativeChainPrefixLaws.planarVector (y j) p)=_root_.DerivativeChainPrefixLaws.planarVector x p := by
    fin_cases p
    · change (∑ j,K j*(y j).re)=x.re
      exact hre
    · change (∑ j,K j*(y j).im)=x.im
      exact him
  ext p q
  have H := _root_.DerivativeChainPrefixLaws.finite_mixed_centering K (fun j => _root_.DerivativeChainPrefixLaws.planarVector (y j) p)
    (fun j => _root_.DerivativeChainPrefixLaws.planarVector (y j) q) (_root_.DerivativeChainPrefixLaws.planarVector x p) (_root_.DerivativeChainPrefixLaws.planarVector x q)
    (_root_.DerivativeChainPrefixLaws.planarVector u p) (_root_.DerivativeChainPrefixLaws.planarVector u q) hs (hcoord p) (hcoord q)
  simpa only [_root_.DerivativeChainPrefixLaws.centeredMomentMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,Matrix.add_apply,_root_.DerivativeChainPrefixLaws.planarVector_sub,Pi.sub_apply] using H
