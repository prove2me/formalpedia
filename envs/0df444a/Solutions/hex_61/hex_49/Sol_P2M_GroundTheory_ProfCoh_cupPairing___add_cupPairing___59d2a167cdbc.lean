-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cupPairing___add_cupPairing___59d2a167cdbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:08:53.647463+00:00
-- url     : https://prove2.me/submissions/1018801f-4425-41bf-8fe7-ac2e6c47009d

import Mathlib
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Theorems.hex_0f.hex_74.Thm_GroundTheory_ProfCoh_cupCochain_pairing_left
import Theorems.hex_1b.hex_c0.Thm_GroundTheory_ProfCoh_cupCochain_pairing_right
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fc.hex_1d.Thm_GroundTheory_GroupCoh_d_cupCochain
import Theorems.hex_5d.hex_3c.Thm_GroundTheory_ProfCoh_cochainOf_cochainsMap_f
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_56.hex_b2.Thm_GroundTheory_ProfCoh_exists_cocycle_map_f_eq_d
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_e4.hex_0f.Thm_P2M_GroundTheory_ProfCoh___cohomology__of_lift_f83686eacb56
import Theorems.hex_ef.hex_99.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b
import Theorems.hex_0b.hex_04.Thm_P2M_GroundTheory_ProfCoh_cupPairing_cohomology__b6b01cd09a90
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.pairingHom_tmul
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S T : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [IsDiscreteRep T.X₁] [IsDiscreteRep T.X₂] [IsDiscreteRep T.X₃]
  {C : Rep.{u} k G} [IsDiscreteRep C]
  (μ₁ : S.X₁ ⊗ T.X₃ ⟶ C) (μ₂ : S.X₂ ⊗ T.X₂ ⟶ C) (μ₃ : S.X₃ ⊗ T.X₁ ⟶ C)
namespace GroundTheory.ProfCoh
theorem _root_.solution (h₁₂ : (S.f ⊗ₘ 𝟙 T.X₂) ≫ μ₂ = (𝟙 S.X₁ ⊗ₘ T.g) ≫ μ₁)
    (h₂₃ : (𝟙 S.X₂ ⊗ₘ T.f) ≫ μ₂ = (S.g ⊗ₘ 𝟙 T.X₁) ≫ μ₃) (hS : S.ShortExact) (hT : T.ShortExact)
    {p p' q q' n : ℕ} (hp : p + 1 = p') (hq : q + 1 = q') (h₁ : p' + q = n) (h₃ : p + q' = n)
    (x : cohomology S.X₃ p) (y : cohomology T.X₃ q) :
    cupPairing μ₁ h₁ (δ hS p p' hp x) y + (-1 : k) ^ p • cupPairing μ₃ h₃ x (δ hT q q' hq y) =
      0 := by
  subst hp hq
  obtain rfl : n = p + q + 1 := by omega
  obtain ⟨x₃, rfl⟩ := cohomologyπ_surjective S.X₃ p x
  obtain ⟨y₃, rfl⟩ := cohomologyπ_surjective T.X₃ q y
  have := hS.epi_g
  have := hT.epi_g
  obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective ((cochainsMap S.g).f p)).1 inferInstance
    (cocycleι S.X₃ p x₃)
  obtain ⟨x₁, hx₁⟩ := exists_cocycle_map_f_eq_d hS (p + 1) x₃ x₂ hx₂
  obtain ⟨y₂, hy₂⟩ := (ModuleCat.epi_iff_surjective ((cochainsMap T.g).f q)).1 inferInstance
    (cocycleι T.X₃ q y₃)
  obtain ⟨y₁, hy₁⟩ := exists_cocycle_map_f_eq_d hT (q + 1) y₃ y₂ hy₂
  have hx₂' : (fun σ => S.g.hom (cochainOf S.X₂ x₂ σ)) = cochainOf S.X₃ (cocycleι S.X₃ p x₃) :=
    congrArg (cochainOf S.X₃) hx₂
  have hx₁' : (fun σ => S.f.hom (cochainOf S.X₁ (cocycleι S.X₁ (p + 1) x₁) σ)) =
      (inhomogeneousCochains.d S.X₂ p).hom (cochainOf S.X₂ x₂) :=
    (congrArg (cochainOf S.X₂) hx₁).trans (cochainOf_d x₂)
  have hy₂' : (fun σ => T.g.hom (cochainOf T.X₂ y₂ σ)) = cochainOf T.X₃ (cocycleι T.X₃ q y₃) :=
    congrArg (cochainOf T.X₃) hy₂
  have hy₁' : (fun σ => T.f.hom (cochainOf T.X₁ (cocycleι T.X₁ (q + 1) y₁) σ)) =
      (inhomogeneousCochains.d T.X₂ q).hom (cochainOf T.X₂ y₂) :=
    (congrArg (cochainOf T.X₂) hy₁).trans (cochainOf_d y₂)
  rw [δ_cohomologyπ_of_lift hS rfl x₃ x₂ hx₂ x₁ hx₁, δ_cohomologyπ_of_lift hT rfl y₃ y₂ hy₂ y₁ hy₁,
    cupPairing_cohomologyπ, cupPairing_cohomologyπ, ← map_smul, ← map_add]
  have key : HomologicalComplex.cyclesMap (cochainsMap μ₁) (p + q + 1) (cupCocycles h₁ x₁ y₃) +
      (-1 : k) ^ p • HomologicalComplex.cyclesMap (cochainsMap μ₃) (p + q + 1)
        (cupCocycles h₃ x₃ y₁) =
      (cochainsComplex C).toCycles (p + q) (p + q + 1)
        ((cochainsMap μ₂).f (p + q) (cupLocallyConstant rfl x₂ y₂)) := by
    apply cocycleι_injective
    apply cochainOf_injective
    have hcomm := ConcreteCategory.congr_hom ((cochainsMap μ₂).comm (p + q) (p + q + 1))
      (cupLocallyConstant rfl x₂ y₂)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcomm
    rw [map_add, map_smul, cochainOf_add, cochainOf_smul, cochainOf_cocycleι_cyclesMap,
      cochainOf_cocycleι_cyclesMap, cocycleι_cupCocycles, cocycleι_cupCocycles,
      cochainOf_cocycleι_toCycles, ← cochainOf_d, hcomm, cochainOf_cochainsMap_f, cochainOf_d]
    simp only [cochainOf_cupLocallyConstant]
    rw [d_cupCochain, ← hx₁', ← hy₁']
    funext σ
    rw [Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
      cupCochain_pairing_left μ₁ μ₂ h₁₂, cupCochain_pairing_right μ₂ μ₃ h₂₃, hx₂', hy₂']
  rw [key, cohomologyπ_toCycles]
end GroundTheory.ProfCoh
