-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.aeval_eq_zero_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:13:22.485089+00:00
-- url     : https://prove2.me/submissions/814c6d06-252a-4f78-abb0-013545beb3d0

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Theorems.hex_98.hex_81.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_of_stable_679799a63dd9
import Theorems.hex_22.hex_d8.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible_map___of_equivariant_97c0b9ccfffb
import Theorems.hex_6d.hex_5c.Thm_GroundTheory_Automorphic_UnitaryAdmissible_mem_toSub
import Theorems.hex_c8.hex_dd.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mem_toSub_bcfee4abd740
import Theorems.hex_62.hex_9f.Thm_GroundTheory_Automorphic_UnitaryAdmissible_sumSq_mem_of_stable
import Theorems.hex_28.hex_53.Thm_GroundTheory_Automorphic_AutomorphicForm_map_aeval_apply_of_intertwine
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
theorem _root_.solution (M : h.GKModule K V) {ι : Type*} [Fintype ι]
    (Z : ι → h.lieSubalgebra) (hZ : ∀ i (t : ℝ), h.expG (t • h.ofLie (Z i)) ∈ K)
    {S m : Submodule (MonoidAlgebra ℂ K) M.σ.asModule} (g : m ≃ₗ[MonoidAlgebra ℂ K] S)
    (q : Polynomial ℂ)
    (hq : ∀ v ∈ toSub M S, Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) q v = 0)
    {x : M.σ.asModule} (hx : x ∈ m) :
    Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) q (M.σ.asModuleEquiv x) = 0 := by
  have hFs : ∀ k, ∀ v ∈ toSub M S, M.σ k v ∈ toSub M S := fun k v hv => σ_mem_toSub M S k hv
  have hCF : ∀ v ∈ toSub M S, (∑ i, M.ρ (Z i) * M.ρ (Z i)) v ∈ toSub M S :=
    fun v hv => sumSq_mem_of_stable M Z hZ hFs hv
  let fm : toSub M S →ₗ[ℂ] V :=
    { toFun := fun w => M.σ.asModuleEquiv (g.symm ⟨M.σ.asModuleEquiv.symm (w : V), w.2⟩ : m)
      map_add' := fun w w' => by
        have e : (⟨M.σ.asModuleEquiv.symm ((w + w' : toSub M S) : V), (w + w').2⟩ : S) =
            ⟨M.σ.asModuleEquiv.symm (w : V), w.2⟩ + ⟨M.σ.asModuleEquiv.symm (w' : V), w'.2⟩ :=
          Subtype.ext (map_add _ _ _)
        rw [e, map_add, Submodule.coe_add, map_add]
      map_smul' := fun a w => by
        have e : (⟨M.σ.asModuleEquiv.symm ((a • w : toSub M S) : V), (a • w).2⟩ : S) =
            a • (⟨M.σ.asModuleEquiv.symm (w : V), w.2⟩ : S) :=
          Subtype.ext (map_smul _ _ _)
        have e2 : g.symm (a • (⟨M.σ.asModuleEquiv.symm (w : V), w.2⟩ : S)) =
            a • g.symm ⟨M.σ.asModuleEquiv.symm (w : V), w.2⟩ := by
          rw [← algebraMap_smul (MonoidAlgebra ℂ K) a, map_smul, algebraMap_smul]
        rw [e, e2, Submodule.coe_smul_of_tower, map_smul]
        rfl }
  have hfm : ∀ k (v : toSub M S), fm ⟨M.σ k v, hFs k v v.2⟩ = M.σ k (fm v) := by
    intro k v
    have e : (⟨M.σ.asModuleEquiv.symm (M.σ k v), hFs k v v.2⟩ : S) =
        MonoidAlgebra.of ℂ K k • (⟨M.σ.asModuleEquiv.symm (v : V), v.2⟩ : S) :=
      Subtype.ext (by rw [Submodule.coe_smul]; exact Representation.asModuleEquiv_symm_map_rho _ _ _)
    show M.σ.asModuleEquiv (g.symm ⟨M.σ.asModuleEquiv.symm (M.σ k v), _⟩ : m) = _
    rw [e, map_smul, Submodule.coe_smul, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_of]
    rfl
  set A : Module.End ℂ (toSub M S) := LinearMap.restrict _ hCF with hA
  have hAC : ∀ w : toSub M S, fm (A w) = (∑ i, M.ρ (Z i) * M.ρ (Z i)) (fm w) := by
    intro w
    have e : A w = ∑ i, (⟨M.ρ (Z i) (M.ρ (Z i) w),
        ρ_mem_of_stable M hFs (hZ i) (ρ_mem_of_stable M hFs (hZ i) w.2)⟩ : toSub M S) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      show (∑ i, M.ρ (Z i) * M.ρ (Z i)) (w : V) = _
      rw [LinearMap.sum_apply]
      rfl
    rw [e, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.mul_apply]
    rw [map_ρ_of_equivariant M hFs fm hfm (hZ i) ⟨_, ρ_mem_of_stable M hFs (hZ i) w.2⟩,
      map_ρ_of_equivariant M hFs fm hfm (hZ i) w]
  have hAsub : ∀ w : toSub M S, ((Polynomial.aeval A q w : toSub M S) : V) =
      Polynomial.aeval (∑ i, M.ρ (Z i) * M.ρ (Z i)) q (w : V) :=
    AutomorphicForm.map_aeval_apply_of_intertwine (toSub M S).subtype (fun _ => rfl) q
  set y : S := g ⟨x, hx⟩ with hy
  have hyF : M.σ.asModuleEquiv (y : M.σ.asModule) ∈ toSub M S := by
    rw [mem_toSub, LinearEquiv.symm_apply_apply]
    exact y.2
  have hfy : fm ⟨_, hyF⟩ = M.σ.asModuleEquiv x := by
    show M.σ.asModuleEquiv (g.symm ⟨M.σ.asModuleEquiv.symm
      (M.σ.asModuleEquiv (y : M.σ.asModule)), _⟩ : m) = _
    have e : (⟨M.σ.asModuleEquiv.symm (M.σ.asModuleEquiv (y : M.σ.asModule)), hyF⟩ : S) = y :=
      Subtype.ext (LinearEquiv.symm_apply_apply _ _)
    rw [e, hy, LinearEquiv.symm_apply_apply]
  have h0 : Polynomial.aeval A q ⟨_, hyF⟩ = 0 :=
    Subtype.ext ((hAsub _).trans (hq _ hyF))
  have h3 := AutomorphicForm.map_aeval_apply_of_intertwine fm hAC q ⟨_, hyF⟩
  rw [h0, map_zero, hfy] at h3
  exact h3.symm
end GroundTheory.Automorphic.UnitaryAdmissible
