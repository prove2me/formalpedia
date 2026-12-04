-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.sup_orthRel_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:30.106677+00:00
-- url     : https://prove2.me/submissions/d10d2072-b563-4ba8-bc5e-c34073af8d70

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Theorems.hex_6d.hex_93.Thm_GroundTheory_Automorphic_AutomorphicForm_orthRel_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {ι : M →ₗ[ℂ] H} {Vc U : Submodule ℂ M} (hU : U ≤ Vc)
    (h : ∀ v ∈ Vc, ∃ W : Submodule ℂ M, W ≤ Vc ∧ FiniteDimensional ℂ W ∧ v ∈ W ∧
      ∀ u ∈ U, ∃ u' ∈ U ⊓ W, ∀ w ∈ W, inner ℂ (ι u) (ι w) = inner ℂ (ι u') (ι w)) :
    U ⊔ orthRel ι Vc U = Vc := by
  refine le_antisymm (sup_le hU (orthRel_le ι Vc U)) fun v hv => ?_
  obtain ⟨W, hWV, hWf, hvW, hW⟩ := h v hv
  set N : Submodule ℂ H := (U ⊓ W).map ι with hN
  have : FiniteDimensional ℂ (U ⊓ W : Submodule ℂ M) :=
    Submodule.finiteDimensional_of_le (inf_le_right : U ⊓ W ≤ W)
  have : FiniteDimensional ℂ N := by rw [hN]; infer_instance
  have hp : N.starProjection (ι v) ∈ N := Submodule.starProjection_apply_mem N (ι v)
  obtain ⟨a, haUW, hax⟩ := Submodule.mem_map.1 hp
  have horth : ι v - N.starProjection (ι v) ∈ Nᗮ := Submodule.sub_starProjection_mem_orthogonal _
  refine Submodule.mem_sup.2 ⟨a, haUW.1, v - a, ⟨hWV (W.sub_mem hvW haUW.2), fun u hu => ?_⟩,
    add_sub_cancel _ _⟩
  obtain ⟨u', hu'UW, hu'⟩ := hW u hu
  rw [hu' (v - a) (W.sub_mem hvW haUW.2), map_sub, hax]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hu'UW) horth
end GroundTheory.Automorphic.AutomorphicForm
