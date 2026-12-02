-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_toSub_of_isSimpleModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:43:39.254794+00:00
-- url     : https://prove2.me/submissions/faabe5e0-d219-473b-a3ef-dfcf96f94996

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Theorems.hex_6d.hex_5c.Thm_GroundTheory_Automorphic_UnitaryAdmissible_mem_toSub
import Theorems.hex_02.hex_2a.Thm_GroundTheory_Automorphic_UnitaryAdmissible_mem_ofStable
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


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
theorem _root_.solution (M : h.GKModule K V)
    {S : Submodule (MonoidAlgebra ℂ K) M.σ.asModule} (hS : IsSimpleModule (MonoidAlgebra ℂ K) S) :
    FiniteDimensional ℂ (toSub M S) ∧ Nontrivial (toSub M S) := by
  have hSnt : Nontrivial S := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) S
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  set O := Submodule.span ℂ (range fun k : K => M.σ k (M.σ.asModuleEquiv (s₀ : M.σ.asModule)))
    with hOdef
  have hOfin : FiniteDimensional ℂ O := M.locallyFinite _
  have hOs : ∀ k, ∀ v ∈ O, M.σ k v ∈ O := by
    intro k v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k', rfl⟩ := hx
      rw [← Module.End.mul_apply, ← map_mul]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    | zero => rw [map_zero]; exact O.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact O.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact O.smul_mem a hx
  have hs₀O : M.σ.asModuleEquiv (s₀ : M.σ.asModule) ∈ O :=
    Submodule.subset_span ⟨1, show M.σ 1 _ = _ by rw [map_one, Module.End.one_apply]⟩
  have hatom : IsAtom S := (isSimpleModule_iff_isAtom).1 hS
  have hSN : S ≤ ofStable M O hOs := by
    rcases hatom.le_iff.1 (inf_le_right : ofStable M O hOs ⊓ S ≤ S) with h0 | h1
    · exfalso
      have hmem : (s₀ : M.σ.asModule) ∈ ofStable M O hOs ⊓ S := ⟨hs₀O, s₀.2⟩
      rw [h0, Submodule.mem_bot] at hmem
      exact hs₀ (Subtype.ext hmem)
    · rw [← h1]
      exact inf_le_left
  have hFO : toSub M S ≤ O := fun v hv => by
    exact (mem_ofStable M O hOs).1 (hSN hv)
  refine ⟨Submodule.finiteDimensional_of_le hFO, ?_⟩
  have hs₀F : M.σ.asModuleEquiv (s₀ : M.σ.asModule) ∈ toSub M S := by
    rw [mem_toSub, LinearEquiv.symm_apply_apply]
    exact s₀.2
  refine ⟨⟨⟨_, hs₀F⟩, 0, fun he => hs₀ ?_⟩⟩
  have h0 : M.σ.asModuleEquiv (s₀ : M.σ.asModule) = 0 := congrArg Subtype.val he
  apply Subtype.ext
  rw [Submodule.coe_zero]
  exact M.σ.asModuleEquiv.injective (h0.trans (map_zero _).symm)
end GroundTheory.Automorphic.UnitaryAdmissible
