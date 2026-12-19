-- Prove2me | solution 1 for DerivativeChainPrefixLaws.bellmanValue_dual
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:46:54.569186+00:00
-- url     : https://prove2.me/submissions/f2c9e71a-ccc7-4232-9c2b-90a26797b1c8

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Theorems.hex_43.hex_91.Thm_DerivativeChainPrefixLaws_finite_linear_duality_of_min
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











theorem weighted_cost_difference {n : ℕ} (a : Fin (n+1) → ℂ)
    (w : Fin (n+1) → ℝ) (K : ℝ) :
    (∑ i,w i*((complexEndpointCost a (a i))^2-K*‖a i-complexCentroid a‖^2))=
      rootLawSquareCost a w-K*rootLawVariance a w := by
  simp only [rootLawSquareCost,rootLawVariance,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring









end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section





theorem balancedWeights_iff_balanceMap {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (w : ι → ℝ) :
    BalancedWeights a u w ↔ (∀ i,0 ≤ w i) ∧ balanceMap a w=(1,u) := by
  simp only [BalancedWeights,balanceMap,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq]

theorem balanced_weights_isCompact {ι : Type*} [Fintype ι] (a : ι → ℂ) (u : ℂ) :
    IsCompact {w : ι → ℝ | BalancedWeights a u w} := by
  have hsub : {w : ι → ℝ | BalancedWeights a u w} ⊆
      Set.univ.pi (fun _ : ι => Set.Icc (0:ℝ) 1) := by
    intro w hw
    refine Set.mem_univ_pi.mpr (fun i => ⟨hw.1 i,?_⟩)
    have H := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    rwa [hw.2.1] at H
  have hclosed : IsClosed {w : ι → ℝ | BalancedWeights a u w} := by
    have he : {w : ι → ℝ | BalancedWeights a u w}=
        (⋂ i : ι,{w : ι → ℝ | 0 ≤ w i}) ∩
        ({w : ι → ℝ | (∑ i,w i)=1} ∩ {w : ι → ℝ | (∑ i,(w i:ℂ)*a i)=u}) := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,BalancedWeights]
    rw [he]
    refine IsClosed.inter (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i)))
      (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi (fun _ : ι => isCompact_Icc)).of_isClosed_subset hclosed hsub

theorem balanced_linear_min {ι : Type*} [Fintype ι] (a : ι → ℂ) (u : ℂ) (c : ι → ℝ)
    (w0 : ι → ℝ) (hw0 : BalancedWeights a u w0) :
    ∃ p : ι → ℝ,BalancedWeights a u p ∧
      ∀ q : ι → ℝ,BalancedWeights a u q → (∑ i,p i*c i) ≤ ∑ i,q i*c i := by
  obtain ⟨p,hp,hmin⟩ := (balanced_weights_isCompact a u).exists_isMinOn ⟨w0,hw0⟩
    (show ContinuousOn (fun w : ι → ℝ => ∑ i,w i*c i) {w | BalancedWeights a u w} by fun_prop)
  exact ⟨p,hp,hmin⟩

end
end DerivativeChainPrefixLaws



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

theorem balanced_linear_dual {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (c : ι → ℝ) (w0 : ι → ℝ)
    (hw0 : BalancedWeights a u w0) (hpos : ∀ i,0 < w0 i) :
    ∃ (p : ι → ℝ) (τ α β : ℝ),BalancedWeights a u p ∧
      (∀ q : ι → ℝ,BalancedWeights a u q → (∑ i,p i*c i) ≤ ∑ i,q i*c i) ∧
      τ=(∑ i,p i*c i) ∧ ∀ i,τ+α*(a i-u).re+β*(a i-u).im ≤ c i := by
  classical
  obtain ⟨p,hp,hmin⟩ := balanced_linear_min a u c w0 hw0
  have hpA : balanceMap a p=(1,u) := ((balancedWeights_iff_balanceMap a u p).mp hp).2
  have hw0A : balanceMap a w0=(1,u) := ((balancedWeights_iff_balanceMap a u w0).mp hw0).2
  obtain ⟨y,hyval,hycost⟩ := finite_linear_duality_of_min (balanceMap a) (costLinearMap c) (1,u)
    p w0 hp.1 hpA hw0A hpos (fun q hq hAq =>
      hmin q ((balancedWeights_iff_balanceMap a u q).2 ⟨hq,hAq⟩))
  let τ := y (1,u)
  let α := y (0,(1:ℂ))
  let β := y (0,Complex.I)
  refine ⟨p,τ,α,β,hp,hmin,hyval,?_⟩
  intro i
  let e : ι → ℝ := fun j => if j=i then 1 else 0
  have hn : ∀ j : ι,0 ≤ e j := by
    intro j
    dsimp [e]
    split_ifs <;> norm_num
  have H := hycost e hn
  have heA : balanceMap a e=(1,a i) := by
    apply Prod.ext
    · simp [balanceMap,e]
    · change (∑ j,(e j:ℂ)*a j)=a i
      have hew (j : ι) : (e j:ℂ)=(if j=i then 1 else 0) := by
        dsimp [e]
        split_ifs <;> simp
      simp_rw [hew]
      simp
  have heC : costLinearMap c e=c i := by simp [costLinearMap,e,ite_mul]
  rw [heA,heC,pair_linear_increment y u (a i)] at H
  simpa only [τ,α,β,mul_comm] using H

theorem balanced_affine_weak_dual {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (c w : ι → ℝ) (hw : BalancedWeights a u w)
    (τ α β : ℝ) (hdual : ∀ i,τ+α*(a i-u).re+β*(a i-u).im ≤ c i) :
    τ ≤ ∑ i,w i*c i := by
  have hmass : (∑ i,(w i:ℂ))=1 := by
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hw.2.1
  have hm : (∑ i,(w i:ℂ)*(a i-u))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2.2,hmass,one_mul,sub_self]
  have hr : (∑ i,w i*(a i-u).re)=0 := by
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re hm
  have hi : (∑ i,w i*(a i-u).im)=0 := by
    simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.zero_im] using congrArg Complex.im hm
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left (hdual i) (hw.1 i))
  have he : (∑ i,w i*(τ+α*(a i-u).re+β*(a i-u).im))=τ := by
    calc
      _ = τ*(∑ i,w i)+α*(∑ i,w i*(a i-u).re)+β*(∑ i,w i*(a i-u).im) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hw.2.1,hr,hi]; ring
  rwa [he] at H



end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation
open DerivativeChainPrefixLaws








theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) (K : ℝ) :
    ∃ α β : ℝ,
      (∀ i,_root_.DerivativeChainPrefixLaws.bellmanValue a K+α*(a i-_root_.DerivativeChainContinuation.complexCentroid a).re+β*(a i-_root_.DerivativeChainContinuation.complexCentroid a).im ≤
        (_root_.DerivativeChainContinuation.complexEndpointCost a (a i))^2-K*‖a i-_root_.DerivativeChainContinuation.complexCentroid a‖^2) ∧
      ∀ τ α' β' : ℝ,
        (∀ i,τ+α'*(a i-_root_.DerivativeChainContinuation.complexCentroid a).re+β'*(a i-_root_.DerivativeChainContinuation.complexCentroid a).im ≤
          (_root_.DerivativeChainContinuation.complexEndpointCost a (a i))^2-K*‖a i-_root_.DerivativeChainContinuation.complexCentroid a‖^2) → τ ≤ _root_.DerivativeChainPrefixLaws.bellmanValue a K := by
  let c : Fin (n+1) → ℝ := fun i => (_root_.DerivativeChainContinuation.complexEndpointCost a (a i))^2-K*‖a i-_root_.DerivativeChainContinuation.complexCentroid a‖^2
  obtain ⟨p,τ,α,β,hp,hmin,hτ,hdual⟩ := _root_.DerivativeChainPrefixLaws.balanced_linear_dual a (_root_.DerivativeChainContinuation.complexCentroid a) c
    (fun _ => (n+1:ℝ)⁻¹) (_root_.DerivativeChainPrefixLaws.uniform_balanced_weights a) (fun _ => by positivity)
  let S : Set ℝ := {q | ∃ w : Fin (n+1) → ℝ,_root_.DerivativeChainPrefixLaws.BalancedWeights a (_root_.DerivativeChainContinuation.complexCentroid a) w ∧
    q=_root_.DerivativeChainPrefixLaws.rootLawSquareCost a w-K*_root_.DerivativeChainPrefixLaws.rootLawVariance a w}
  have hm : (∑ i,p i*c i) ∈ S := ⟨p,hp,_root_.DerivativeChainPrefixLaws.weighted_cost_difference a p K⟩
  have hl : IsLeast S (∑ i,p i*c i) := by
    refine ⟨hm,?_⟩
    rintro q ⟨w,hw,rfl⟩
    rw [← _root_.DerivativeChainPrefixLaws.weighted_cost_difference a w K]
    exact hmin w hw
  have hf : _root_.DerivativeChainPrefixLaws.bellmanValue a K=(∑ i,p i*c i) := hl.csInf_eq
  have ht : τ=_root_.DerivativeChainPrefixLaws.bellmanValue a K := hτ.trans hf.symm
  refine ⟨α,β,?_,?_⟩
  · intro i
    simpa only [ht,c] using hdual i
  · intro t A B hOther
    have H := _root_.DerivativeChainPrefixLaws.balanced_affine_weak_dual a (_root_.DerivativeChainContinuation.complexCentroid a) c p hp t A B hOther
    exact H.trans_eq hf.symm
