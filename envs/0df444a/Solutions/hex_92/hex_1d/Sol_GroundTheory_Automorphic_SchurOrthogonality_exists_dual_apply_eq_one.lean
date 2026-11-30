-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.exists_dual_apply_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:06.834184+00:00
-- url     : https://prove2.me/submissions/5a23b0a2-6861-4e0c-be74-82df6258248a

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_a8.hex_dc.Thm_GroundTheory_Automorphic_fixedContragredientEquiv_apply
import Theorems.hex_a6.hex_fc.Thm_GroundTheory_Automorphic_isSmooth_iff_forall_exists
import Theorems.hex_e7.hex_5a.Thm_GroundTheory_Automorphic_restrictFixed_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπs : IsSmooth π) [π.IsIrreducible] :
    ∃ (v : V) (ψ : smoothVectors (Representation.dual π)), (ψ : Module.Dual ℂ V) v = 1 := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  obtain ⟨K, hKc, hKo, hvK⟩ := (isSmooth_iff_forall_exists π).1 hπs v
  have hx : (⟨v, hvK⟩ : fixedVectors π K) ≠ 0 := fun h => hv (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ (fixedVectors π K), f ⟨v, hvK⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
  set e := fixedContragredientEquiv hπs hKc hKo
  have hval : (((e.symm f : fixedVectors (contragredient π) K) :
      smoothVectors (Representation.dual π)) : Module.Dual ℂ V) v = f ⟨v, hvK⟩ := by
    have h2 : e (e.symm f) = f := e.apply_symm_apply f
    conv_rhs => rw [← h2]
    rw [fixedContragredientEquiv_apply, restrictFixed_apply]
  refine ⟨v, (f ⟨v, hvK⟩)⁻¹ • ((e.symm f : fixedVectors (contragredient π) K) :
    smoothVectors (Representation.dual π)), ?_⟩
  rw [Submodule.coe_smul, LinearMap.smul_apply, hval, smul_eq_mul, inv_mul_cancel₀ hf]
end GroundTheory.Automorphic.SchurOrthogonality
