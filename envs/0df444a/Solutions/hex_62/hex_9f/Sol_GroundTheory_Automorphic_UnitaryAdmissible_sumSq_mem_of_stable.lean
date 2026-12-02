-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.sumSq_mem_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:50.440282+00:00
-- url     : https://prove2.me/submissions/88062eba-373c-4841-92ec-4ac688137d3e

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Theorems.hex_98.hex_81.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_of_stable_679799a63dd9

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
theorem _root_.solution (M : h.GKModule K V) {ι : Type*} [Fintype ι]
    (Z : ι → h.lieSubalgebra) (hZ : ∀ i (t : ℝ), h.expG (t • h.ofLie (Z i)) ∈ K) {F : Submodule ℂ V}
    (hF : ∀ k, ∀ v ∈ F, M.σ k v ∈ F) {v : V} (hv : v ∈ F) :
    (∑ i, M.ρ (Z i) * M.ρ (Z i)) v ∈ F := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    ρ_mem_of_stable M hF (hZ i) (ρ_mem_of_stable M hF (hZ i) hv)
end GroundTheory.Automorphic.UnitaryAdmissible
