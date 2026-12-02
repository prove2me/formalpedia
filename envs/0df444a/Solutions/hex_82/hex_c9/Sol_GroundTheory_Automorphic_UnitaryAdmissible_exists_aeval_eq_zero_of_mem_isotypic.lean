-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.exists_aeval_eq_zero_of_mem_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:52.981153+00:00
-- url     : https://prove2.me/submissions/8e50ce20-8d7d-4dc0-bdad-f909ea943a47

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Theorems.hex_c8.hex_dd.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_toSub_bcfee4abd740
import Theorems.hex_62.hex_9f.Thm_GroundTheory_Automorphic_UnitaryAdmissible_sumSq_mem_of_stable
import Theorems.hex_ab.hex_5a.Thm_GroundTheory_Automorphic_UnitaryAdmissible_aeval_eq_zero_of_equiv
import Theorems.hex_4b.hex_da.Thm_GroundTheory_Automorphic_UnitaryAdmissible_finiteDimensional_toSub_of_isSimpleModule
import Theorems.hex_28.hex_53.Thm_GroundTheory_Automorphic_AutomorphicForm_map_aeval_apply_of_intertwine
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
    (Z : ι → h.lieSubalgebra) (hZ : ∀ i (t : ℝ), h.expG (t • h.ofLie (Z i)) ∈ K)
    {c : Submodule (MonoidAlgebra ℂ K) M.σ.asModule}
    (hc : c ∈ isotypicComponents (MonoidAlgebra ℂ K) M.σ.asModule) :
    ∃ q : Polynomial ℂ, q.Monic ∧ 0 < q.natDegree ∧
      ∀ v : V, M.σ.asModuleEquiv.symm v ∈ c →
        Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) q v = 0 := by
  obtain ⟨S, hS, rfl⟩ := hc
  obtain ⟨hFfin, hFnt⟩ := finiteDimensional_toSub_of_isSimpleModule M hS
  have hFs : ∀ k, ∀ v ∈ toSub M S, M.σ k v ∈ toSub M S := fun k v hv => σ_mem_toSub M S k hv
  have hCF : ∀ v ∈ toSub M S, (∑ i, M.ρ (Z i) * M.ρ (Z i)) v ∈ toSub M S :=
    fun v hv => sumSq_mem_of_stable M Z hZ hFs hv
  let A : Module.End ℂ (toSub M S) := LinearMap.restrict _ hCF
  refine ⟨A.charpoly, LinearMap.charpoly_monic A, ?_, ?_⟩
  · rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_pos
  have hvanF : ∀ v ∈ toSub M S, Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) A.charpoly v = 0 := by
    intro v hv
    have := AutomorphicForm.map_aeval_apply_of_intertwine (toSub M S).subtype (A := A)
      (B := ∑ i, M.ρ (Z i) * M.ρ (Z i)) (fun _ => rfl) A.charpoly ⟨v, hv⟩
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at this
    exact this.symm
  intro v hv
  have hv' : M.σ.asModuleEquiv.symm v ∈ ⨆ m : {m : Submodule (MonoidAlgebra ℂ K) M.σ.asModule |
      Nonempty (m ≃ₗ[MonoidAlgebra ℂ K] S)}, m.1 := by
    rw [← sSup_eq_iSup']
    exact hv
  have key := Submodule.iSup_induction _ (motive := fun x =>
    Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) A.charpoly (M.σ.asModuleEquiv x) = 0) hv'
    (fun m x hx => aeval_eq_zero_of_equiv M Z hZ m.2.some A.charpoly hvanF hx)
    (by rw [map_zero, map_zero])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, add_zero])
  rwa [LinearEquiv.apply_symm_apply] at key
end GroundTheory.Automorphic.UnitaryAdmissible
