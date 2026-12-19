-- Prove2me | solution 1 for PositivityTheory.TfC.CuspProjectionOrthogonality.occ_loccomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:06:09.908299+00:00
-- url     : https://prove2.me/submissions/82b82091-a14c-4df0-b9bf-4c057b031685

import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Theorems.hex_77.hex_29.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_isClosed_cuspPart
import Theorems.hex_5c.hex_74.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_isInvariant_cuspPart
import Theorems.hex_9b.hex_bb.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_isMinimal_cuspPart
import Theorems.hex_61.hex_71.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_famF_equivariant
import Theorems.hex_2a.hex_54.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_inner_clsL_eq_zero
import Theorems.hex_87.hex_2d.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_isAdmissible
import Theorems.hex_7a.hex_c7.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_nonempty_adelicDecomposition_ofL2Summand
import Theorems.hex_04.hex_f6.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_topologicalClosure_map_ofL2Summand
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_f4.hex_07.Thm_GroundTheory_Automorphic_UnitaryRep_isIrreducible_restrict_of_isMinimal
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.CuspProjectionOrthogonality
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.TfC.CuspProjectionOrthogonality
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ))), V ≤ cuspidalL2 μ → IsClosed (V : Set (Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ))) → (rightRegularRep (rationalGLOne K n) μ).IsInvariant V → V ≠ ⊥ → (∀ V' ≤ V, IsClosed (V' : Set (Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ))) → (rightRegularRep (rationalGLOne K n) μ).IsInvariant V' → V' = ⊥ ∨ V' = V) → ∀ (w : HeightOneSpectrum (𝓞 K)), ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (π : Representation ℂ (GL (Fin n) (w.adicCompletion K)) W), GroundTheory.Automorphic.IsAdmissible π ∧ π.IsIrreducible ∧ ∃ F : Set (W →ₗ[ℂ] Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)), (∀ f ∈ F, (∀ x, f x ∈ V) ∧ ∀ g x, f (π g x) = rightRegularRep (rationalGLOne K n) μ (MultiplicityOne.finProj K n (AdelicGLn.localEmbedding w g)) (f x)) ∧ ∀ u ∈ V, u ≠ 0 → ∃ f ∈ F, ∃ x, inner ℂ (f x) u ≠ 0 := by
  intro K _ _ n μ _ V hle hcl hinv hne hirr w
  have : CompleteSpace (cuspPart μ V) := (isClosed_cuspPart μ V hcl).completeSpace_coe
  have hV0 := isInvariant_cuspPart μ V hinv
  have hirr0 := UnitaryRep.isIrreducible_restrict_of_isMinimal (π := cuspRepT μ) hV0
    (isMinimal_cuspPart μ V hle hcl hinv hne hirr)
  have hD := CuspidalAutomorphicRepresentation.nonempty_adelicDecomposition_ofL2Summand
    (cuspPart μ V) hV0 hirr0
  set P := CuspidalAutomorphicRepresentation.ofL2Summand (cuspPart μ V) hV0 hirr0 with hP
  obtain ⟨D⟩ := hD
  have hmem : ∀ c : P.carrier, clsL μ P c ∈ V := fun c => c.2.2
  refine ⟨D.finite.W w, inferInstance, inferInstance, D.finite.π w, D.finite.isAdmissible w,
    D.finite.isIrreducible w, {f | ∃ a x hx, f = famF μ P D w a x hx}, ?_, ?_⟩
  · rintro f ⟨a, x, hx, rfl⟩
    exact ⟨fun y => hmem _, fun g y => famF_equivariant μ P D w a x hx g y⟩
  · intro u hu hu0
    by_contra hall
    push_neg at hall
    have h0 : ∀ a x hx y, inner ℂ (famF μ P D w a x hx y) u = 0 :=
      fun a x hx y => hall _ ⟨a, x, hx, rfl⟩ y
    have hc := inner_clsL_eq_zero μ P D w u h0
    let u0 : CuspL2 μ := ⟨u, hle hu⟩
    have hu0' : u0 ∈ (P.carrier.map (cuspVecL μ))ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨c, hc', rfl⟩
      exact hc ⟨c, hc'⟩
    have hmemV : u0 ∈ (P.carrier.map (cuspVecL μ)).topologicalClosure := by
      rw [hP, CuspidalAutomorphicRepresentation.topologicalClosure_map_ofL2Summand]
      exact hu
    rw [← Submodule.orthogonal_orthogonal_eq_closure] at hmemV
    have h1 := Submodule.inner_right_of_mem_orthogonal hu0' hmemV
    rw [inner_self_eq_zero] at h1
    exact hu0 (congrArg Subtype.val h1)
end PositivityTheory.TfC.CuspProjectionOrthogonality
