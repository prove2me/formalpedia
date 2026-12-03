-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.lift_adjoin_heckeOps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:22.552312+00:00
-- url     : https://prove2.me/submissions/ab73be34-b636-43d9-8c86-b6ced87c63a3

import Mathlib
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_a5.hex_c4.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Window
import Definitions.hex_45.hex_65.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Irreducible
import Theorems.hex_09.hex_ae.Thm_GroundTheory_Automorphic_RestrictedTensor_map_update_id_mul
import Theorems.hex_89.hex_b3.Thm_GroundTheory_Automorphic_RestrictedTensor_map_update_id_one
import Theorems.hex_5e.hex_4e.Thm_GroundTheory_Automorphic_RestrictedTensor_coe_windowEmbedFixed
import Theorems.hex_ef.hex_9c.Thm_GroundTheory_Automorphic_RestrictedTensor_coe_fixedProj_tprod
import Theorems.hex_fe.hex_d2.Thm_GroundTheory_Automorphic_RestrictedTensor_coe_restrictedTensorRep_apply
import Theorems.hex_86.hex_84.Thm_GroundTheory_Automorphic_RestrictedTensor_heckeOp_apply
import Theorems.hex_f5.hex_4b.Thm_GroundTheory_Automorphic_RestrictedTensor_heckeOp_mem_heckeOps
import Theorems.hex_80.hex_17.Thm_GroundTheory_Automorphic_RestrictedTensor_isOpen_boxSubgroup
import Theorems.hex_54.hex_ad.Thm_GroundTheory_Automorphic_RestrictedTensor_isRestricted_extend
import Theorems.hex_f5.hex_84.Thm_GroundTheory_Automorphic_RestrictedTensor_tensorRep_mulSingle_tprod
import Theorems.hex_cd.hex_72.Thm_GroundTheory_Automorphic_RestrictedTensor_windowEmbed_tprod
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem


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
open GroundTheory.Automorphic.RestrictedTensor
open PiTensorProduct Filter Function Module Set Topology
open scoped TensorProduct RestrictedProduct
variable {ι : Type*} {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
variable {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, TotallyDisconnectedSpace (G v)]
  {K : ∀ v, Subgroup (G v)} [hKo : Fact (∀ v, IsOpen (K v : Set (G v)))]
  [hKc : ∀ v, CompactSpace (K v)]
  {π : ∀ v, Representation ℂ (G v) (V v)} {ξ : ∀ v, V v}
variable (hπ : ∀ v, IsSmooth (π v)) (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (K v))
  {K' : ∀ v, Subgroup (G v)} (hK'c : ∀ v, IsCompact (K' v : Set (G v)))
  (hK'o : ∀ v, IsOpen (K' v : Set (G v))) (hK'e : ∀ᶠ v in cofinite, K' v = K v)
  [DecidableEq ι] (S : Finset ι) (hSK : ∀ v ∉ S, K' v = K v)
  (hSξ : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (K v))
include hπ hK'c hK'o hK'e
namespace GroundTheory.Automorphic.RestrictedTensor
theorem _root_.solution (v : S) {a : End ℂ (fixedVectors (π v) (K' v))}
    (ha : a ∈ Algebra.adjoin ℂ (heckeOps (hπ v) (hK'c v) (hK'o v))) :
    ∃ A ∈ Algebra.adjoin ℂ (heckeOps (isSmooth_restrictedTensorRep hπ hξ)
        (isCompact_boxSubgroup_of_eq hK'c hK'e) (isOpen_boxSubgroup hK'o hK'e)),
      ∀ t, A (windowEmbedFixed hξ S hSK hSξ t) =
        windowEmbedFixed hξ S hSK hSξ
          (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) v a) t) := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    refine ⟨heckeOp _ _ _ (RestrictedProduct.mulSingle K v g),
      Algebra.subset_adjoin (heckeOp_mem_heckeOps _ _ _ _), fun t => ?_⟩
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c w =>
      rw [map_smul, map_smul, map_smul, map_smul]
      congr 1
      refine Subtype.ext (Subtype.ext ?_)
      rw [heckeOp_apply]
      have hx : IsRestricted ξ (extend ξ S fun u => (w u : V u)) := isRestricted_extend ξ S _
      have hx' : IsRestricted ξ (Function.update (extend ξ S fun u => (w u : V u)) v
          (π v g (w v))) := hx.update _ _
      have hρ : restrictedTensorRep π ξ hξ (RestrictedProduct.mulSingle K v g)
          (windowEmbedFixed hξ S hSK hSξ (tprod ℂ w) : restrictedTensor ξ) =
          ⟨tprod ℂ _, tprod_mem_restrictedTensor hx'⟩ := by
        refine Subtype.ext ?_
        rw [coe_restrictedTensorRep_apply, coe_windowEmbedFixed, windowEmbed_tprod,
          tensorRep_mulSingle_tprod]
        congr 2
        simp [extend]
      rw [hρ, coe_fixedProj_tprod hπ hξ hK'c hK'o hK'e hx', coe_windowEmbedFixed,
        PiTensorProduct.map_tprod, windowEmbed_tprod]
      congr 1
      funext u
      by_cases huv : u = v
      · subst huv
        simp [extend, heckeOp_apply]
      · rw [Function.update_of_ne huv]
        unfold extend
        split_ifs with hu
        · have hne : (⟨u, hu⟩ : S) ≠ v := fun h => huv (congrArg Subtype.val h)
          dsimp only
          rw [Function.update_of_ne hne]
          exact fixedProj_apply_of_mem (hπ u) (hK'c u) (hK'o u) (w ⟨u, hu⟩).2
        · exact fixedProj_apply_of_mem (hπ u) (hK'c u) (hK'o u) (hSK u hu ▸ hSξ u hu)
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | algebraMap c =>
    refine ⟨algebraMap ℂ _ c, Subalgebra.algebraMap_mem _ c, fun t => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      PiTensorProduct.map_update_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      map_update_id_one]
    rfl
  | add a b _ _ ha hb =>
    obtain ⟨A, hA, hAt⟩ := ha
    obtain ⟨B, hB, hBt⟩ := hb
    refine ⟨A + B, Subalgebra.add_mem _ hA hB, fun t => ?_⟩
    rw [PiTensorProduct.map_update_add, LinearMap.add_apply, LinearMap.add_apply, hAt, hBt,
      map_add]
  | mul a b _ _ ha hb =>
    obtain ⟨A, hA, hAt⟩ := ha
    obtain ⟨B, hB, hBt⟩ := hb
    refine ⟨A * B, Subalgebra.mul_mem _ hA hB, fun t => ?_⟩
    rw [Module.End.mul_apply, hBt, hAt, map_update_id_mul, Module.End.mul_apply]
end GroundTheory.Automorphic.RestrictedTensor
