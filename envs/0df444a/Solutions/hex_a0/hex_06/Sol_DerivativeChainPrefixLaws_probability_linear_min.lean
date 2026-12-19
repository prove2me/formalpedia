-- Prove2me | solution 1 for DerivativeChainPrefixLaws.probability_linear_min
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:44:20.809395+00:00
-- url     : https://prove2.me/submissions/4753027f-676e-417b-b210-acd19095f365

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Theorems.hex_84.hex_8a.Thm_DerivativeChainPrefixLaws_nonnegative_linear_fiber_isCompact_of_bound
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
namespace DerivativeChainPrefixLaws
noncomputable section



theorem nonnegative_linear_min_of_bound {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (c B w0 : ι → ℝ)
    (hw0 : ∀ i,0 ≤ w0 i) (hA0 : A w0=b)
    (hbound : ∀ w : ι → ℝ,(∀ i,0 ≤ w i) → A w=b → ∀ i,w i ≤ B i) :
    ∃ p : ι → ℝ,(∀ i,0 ≤ p i) ∧ A p=b ∧
      ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → A q=b → (∑ i,p i*c i) ≤ ∑ i,q i*c i := by
  obtain ⟨p,hp,hmin⟩ := (nonnegative_linear_fiber_isCompact_of_bound A b B hbound).exists_isMinOn
    ⟨w0,hw0,hA0⟩ (show ContinuousOn (fun w : ι → ℝ => ∑ i,w i*c i)
      {w | (∀ i,0 ≤ w i) ∧ A w=b} by fun_prop)
  exact ⟨p,hp.1,hp.2,fun q hq hAq => hmin ⟨hq,hAq⟩⟩



end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainPrefixLaws






theorem solution {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (c w0 : ι → ℝ)
    (hw0 : ∀ i,0 ≤ w0 i) (hs0 : ∑ i,w0 i=1) (hA0 : A w0=b) :
    ∃ p : ι → ℝ,(∀ i,0 ≤ p i) ∧ (∑ i,p i=1) ∧ A p=b ∧
      ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → (∑ i,q i=1) → A q=b →
        (∑ i,p i*c i) ≤ ∑ i,q i*c i := by
  let mass := _root_.DerivativeChainPrefixLaws.costLinearMap (fun _ : ι => (1:ℝ))
  let A' := mass.prod A
  have h0 : A' w0=(1,b) := by
    apply Prod.ext
    · change (∑ i,w0 i*1)=1
      simpa only [mul_one] using hs0
    · exact hA0
  have hbound : ∀ w : ι → ℝ,(∀ i,0 ≤ w i) → A' w=(1,b) → ∀ i,w i ≤ (1:ℝ) := by
    intro w hw hA i
    have hs : (∑ j,w j)=1 := by
      have H := congrArg Prod.fst hA
      change (∑ j,w j*1)=1 at H
      simpa only [mul_one] using H
    have H := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
    rwa [hs] at H
  obtain ⟨p,hp,hAp,hmin⟩ := _root_.DerivativeChainPrefixLaws.nonnegative_linear_min_of_bound A' (1,b) c (fun _ => 1) w0 hw0 h0 hbound
  have hps : (∑ i,p i)=1 := by
    have H := congrArg Prod.fst hAp
    change (∑ i,p i*1)=1 at H
    simpa only [mul_one] using H
  have hpA : A p=b := congrArg Prod.snd hAp
  refine ⟨p,hp,hps,hpA,?_⟩
  intro q hq hqs hAq
  apply hmin q hq
  apply Prod.ext
  · change (∑ i,q i*1)=1
    simpa only [mul_one] using hqs
  · exact hAq
