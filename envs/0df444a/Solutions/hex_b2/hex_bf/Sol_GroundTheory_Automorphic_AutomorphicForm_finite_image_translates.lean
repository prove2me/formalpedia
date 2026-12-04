-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.finite_image_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:08.593325+00:00
-- url     : https://prove2.me/submissions/2585047f-7c5c-469f-9dd9-dae618e1165f

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul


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
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) {v : V}
    (hv : IsOpen (stabilizerOf ρ v : Set G)) {C : Set G} (hC : IsCompact C) :
    ((fun g => ρ g v) '' C).Finite := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun c : G => (fun x => c⁻¹ * x) ⁻¹' (stabilizerOf ρ v : Set G))
    (fun c => hv.preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.2 ⟨x, show x⁻¹ * x ∈ (stabilizerOf ρ v : Set G) by
      rw [inv_mul_cancel]; exact one_mem _⟩)
  refine ((t.finite_toSet).image fun c => ρ c v).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨c, hc, hck⟩ := Set.mem_iUnion₂.1 (ht hk)
  refine ⟨c, hc, ?_⟩
  have h1 : ρ (c⁻¹ * k) v = v := hck
  change ρ c v = ρ k v
  conv_lhs => rw [← h1]
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
end GroundTheory.Automorphic.AutomorphicForm
