-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_of_stable_679799a63dd9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:55.988796+00:00
-- url     : https://prove2.me/submissions/a2b362e6-61f2-48d2-b0f2-75368589c510

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open Module Set GKTensor
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (M : h.GKModule K V) {F : Submodule ℂ V}
    (hF : ∀ k, ∀ v ∈ F, M.σ k v ∈ F) {Z : h.lieSubalgebra}
    (hZ : ∀ t : ℝ, h.expG (t • h.ofLie Z) ∈ K) {v : V} (hv : v ∈ F) : M.ρ Z v ∈ F := by
  by_contra hnot
  obtain ⟨ψ, hψ, hψF⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hd := M.hasDerivAt_coeff (h.ofLie Z) hZ ψ v
  have h0 : (fun t : ℝ => ψ (M.σ ⟨h.expG (t • h.ofLie Z), hZ t⟩ v)) = fun _ => 0 := by
    funext t
    have hm : ψ (M.σ ⟨_, hZ t⟩ v) ∈ F.map ψ := ⟨_, hF _ v hv, rfl⟩
    rw [hψF] at hm
    exact (Submodule.mem_bot ℂ).1 hm
  rw [h0] at hd
  exact hψ (hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
end GroundTheory.Automorphic.UnitaryAdmissible
