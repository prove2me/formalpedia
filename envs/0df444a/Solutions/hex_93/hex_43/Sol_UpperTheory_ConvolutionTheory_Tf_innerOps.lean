-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Tf.innerOps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:53:54.732072+00:00
-- url     : https://prove2.me/submissions/13f76efd-7c72-4a61-92c3-edce04a6ec35

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_f6.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_InnerOps
import Theorems.hex_97.hex_7f.Thm_GroundTheory_Automorphic_MultiplicityOne_continuous_finProj
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_bd.hex_c9.Thm_GroundTheory_Automorphic_UnitaryRep_comp_integrated_of_mem_intertwiners
import Theorems.hex_89.hex_01.Thm_GroundTheory_Automorphic_UnitaryRep_isInvariant_iff_commute_starProjection
import Theorems.hex_89.hex_21.Thm_GroundTheory_Automorphic_UnitaryRep_mem_intertwiners_self_iff
import Theorems.hex_78.hex_46.Thm_UpperTheory_ConvolutionTheory_Tf_commPrj
import Theorems.hex_c1.hex_3d.Thm_UpperTheory_ConvolutionTheory_Tf_hopBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
namespace UpperTheory.ConvolutionTheory.Tf
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure],
      (∀ (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (β : TI K n), (∀ V : Submodule ℂ (LL μ), IsClosed (V : Set (LL μ)) → (rightRegularRep (rationalGLOne K n) μ).IsInvariant V → Oinf μ ν β ∘L prj V = prj V ∘L Oinf μ ν β)) ∧
      (∀ (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure] (e : TF K n), (∀ V : Submodule ℂ (LL μ), IsClosed (V : Set (LL μ)) → (rightRegularRep (rationalGLOne K n) μ).IsInvariant V → Ofin μ m e ∘L prj V = prj V ∘L Ofin μ m e)) ∧
      (∀ f : TG K n, (∀ V : Submodule ℂ (LL μ), IsClosed (V : Set (LL μ)) → (rightRegularRep (rationalGLOne K n) μ).IsInvariant V → RR μ f ∘L prj V = prj V ∘L RR μ f)) ∧
      (∀ h, (∀ V : Submodule ℂ (LL μ), IsClosed (V : Set (LL μ)) → (rightRegularRep (rationalGLOne K n) μ).IsInvariant V → rhoF μ h ∘L prj V = prj V ∘L rhoF μ h)) ∧ (∀ U, (∀ V : Submodule ℂ (LL μ), IsClosed (V : Set (LL μ)) → (rightRegularRep (rationalGLOne K n) μ).IsInvariant V → prj (fixF μ U) ∘L prj V = prj V ∘L prj (fixF μ U))) ∧
      ∀ (w : Pl K) (J : Subgroup (GL (Fin n) (w.adicCompletion K))) (x : GL (Fin n) (w.adicCompletion K)), IsOpen (J : Set (GL (Fin n) (w.adicCompletion K))) → IsCompact (J : Set (GL (Fin n) (w.adicCompletion K))) →
        (∀ V : Submodule ℂ (LL μ), IsClosed (V : Set (LL μ)) → (rightRegularRep (rationalGLOne K n) μ).IsInvariant V → Hop μ w J x ∘L prj V = prj V ∘L Hop μ w J x) := by
  intro K _ _ n μ _
  have hI : ∀ V : Submodule ℂ (LL μ), IsClosed (V : Set (LL μ)) →
      (rightRegularRep (rationalGLOne K n) μ).IsInvariant V →
      ∀ g, Commute (prj V) (rightRegularRep (rationalGLOne K n) μ g) := by
    intro V hc hi g
    have hi' : (rightRegularRep (rationalGLOne K n) μ).IsInvariant V.topologicalClosure := by
      rw [hc.submodule_topologicalClosure_eq]; exact hi
    exact ((UnitaryRep.isInvariant_iff_commute_starProjection V.topologicalClosure).mp hi' g).symm
  have hF : ∀ V : Submodule ℂ (LL μ), IsClosed (V : Set (LL μ)) →
      (rightRegularRep (rationalGLOne K n) μ).IsInvariant V → ∀ h, Commute (prj V) (rhoF μ h) :=
    fun V hc hi h => hI V hc hi _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ν _ β V hc hi
    have hT : prj V ∈ ((rightRegularRep (rationalGLOne K n) μ).compHom (archP K n) continuous_archP).intertwiners
        ((rightRegularRep (rationalGLOne K n) μ).compHom (archP K n) continuous_archP) :=
      fun g v => congrArg (fun S : LL μ →L[ℂ] LL μ => S v) (hI V hc hi (archP K n g)).eq
    exact (UnitaryRep.comp_integrated_of_mem_intertwiners _ ν hT (UnitaryRep.ccToL1 ν β)).symm
  · intro m _ e V hc hi
    have hT : prj V ∈ ((rightRegularRep (rationalGLOne K n) μ).compHom (MultiplicityOne.finProj K n)
          MultiplicityOne.continuous_finProj).intertwiners
        ((rightRegularRep (rationalGLOne K n) μ).compHom (MultiplicityOne.finProj K n)
          MultiplicityOne.continuous_finProj) :=
      fun g v => congrArg (fun S : LL μ →L[ℂ] LL μ => S v) (hI V hc hi (MultiplicityOne.finProj K n g)).eq
    exact (UnitaryRep.comp_integrated_of_mem_intertwiners _ m hT (UnitaryRep.ccToL1 m e)).symm
  · intro f V hc hi
    have hT : prj V ∈ (rightRegularRep (rationalGLOne K n) μ).intertwiners
        (rightRegularRep (rationalGLOne K n) μ) :=
      UnitaryRep.mem_intertwiners_self_iff.mpr (hI V hc hi)
    exact (UnitaryRep.comp_integrated_of_mem_intertwiners _ μ hT (UnitaryRep.ccToL1 μ f)).symm
  · intro h V hc hi
    exact (hF V hc hi h).eq.symm
  · intro U V hc hi
    exact ((UpperTheory.ConvolutionTheory.Tf.commPrj K n μ U).2.2.2.2.2.2.2.2 (prj V) fun u _ => hF V hc hi u).eq.symm
  · intro w J x ho hk V hc hi
    exact ((UpperTheory.ConvolutionTheory.Tf.hopBasic K n μ w J x ho hk).2.2.2.2.1 (prj V)
      fun g => hF V hc hi _).eq.symm
end UpperTheory.ConvolutionTheory.Tf
