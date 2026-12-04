-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Tf.locEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:33:20.443901+00:00
-- url     : https://prove2.me/submissions/e510ef7e-37a3-4791-b276-9d184ced3680

import Mathlib
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
open scoped RestrictedProduct in
private theorem cont_mulSingle {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (A : ∀ i, Subgroup (G i)) (v : ι) : Continuous (RestrictedProduct.mulSingle A v) := by
  have hS : Filter.cofinite ≤ Filter.principal ({v}ᶜ : Set ι) := by
    rw [Filter.le_principal_iff]
    exact (Set.finite_singleton v).compl_mem_cofinite
  let g : G v → Πʳ i, [G i, A i]_[Filter.principal ({v}ᶜ : Set ι)] := fun x =>
    ⟨Pi.mulSingle v x, by
      rw [Filter.eventually_principal]
      intro i hi
      rw [Pi.mulSingle_eq_of_ne hi]
      exact one_mem _⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.mpr (continuous_mulSingle v)
  exact (RestrictedProduct.continuous_inclusion hS).comp hg
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
namespace UpperTheory.ConvolutionTheory.Tf
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : HeightOneSpectrum (𝓞 K)),
      Continuous (AdelicGLn.localEmbedding (K := K) (n := n) v) ∧
      (∀ x, finAt v (finEmb K n (AdelicGLn.localEmbedding v x)) = x) ∧
      (∀ w, w ≠ v → ∀ x, finAt w (finEmb K n (AdelicGLn.localEmbedding v x)) = 1) ∧
      (∀ w, w ≠ v → ∀ x y, AdelicGLn.localEmbedding (K := K) (n := n) v x * AdelicGLn.localEmbedding w y =
        AdelicGLn.localEmbedding w y * AdelicGLn.localEmbedding v x) ∧
      ∀ (h : AdelicGLn.FiniteAdelicGL K n), finAt v (finEmb K n h) = 1 → ∀ x,
        AdelicGLn.localEmbedding v x * h = h * AdelicGLn.localEmbedding v x := by
  classical
  intro K _ _ n v
  have e : ∀ (w : HeightOneSpectrum (𝓞 K)) (y : AdelicGLn.FiniteAdelicGL K n),
      finAt w (finEmb K n y) = AdelicGLn.finiteRestrictedEquiv K n y w := fun w y => rfl
  have a : ∀ (u w : HeightOneSpectrum (𝓞 K)) x, AdelicGLn.finiteRestrictedEquiv K n (AdelicGLn.localEmbedding u x) w =
      Pi.mulSingle (M := fun t : HeightOneSpectrum (𝓞 K) => GL (Fin n) (t.adicCompletion K)) u x w := by
    intro u w x
    change AdelicGLn.finiteRestrictedEquiv K n ((AdelicGLn.finiteRestrictedEquiv K n).symm _) w = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact RestrictedProduct.coe_mulSingle_apply _ _ _ _
  have c : ∀ (h : AdelicGLn.FiniteAdelicGL K n), finAt v (finEmb K n h) = 1 → ∀ x,
        AdelicGLn.localEmbedding v x * h = h * AdelicGLn.localEmbedding v x := by
    intro h hh x
    apply (AdelicGLn.finiteRestrictedEquiv K n).injective
    refine DFunLike.ext _ _ fun w => ?_
    rw [map_mul, map_mul, RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, a]
    by_cases hw : w = v
    · subst hw
      rw [← e, hh, mul_one, one_mul]
    · rw [Pi.mulSingle_eq_of_ne hw, mul_one, one_mul]
  refine ⟨(AdelicGLn.finiteRestrictedEquiv K n).symm.continuous.comp (cont_mulSingle _ v), fun x => ?_,
    fun w hw x => ?_, fun w hw x y => c _ ?_ x, c⟩
  · rw [e, a, Pi.mulSingle_eq_same]
  · rw [e, a, Pi.mulSingle_eq_of_ne hw]
  · rw [e, a, Pi.mulSingle_eq_of_ne hw.symm]
end UpperTheory.ConvolutionTheory.Tf
