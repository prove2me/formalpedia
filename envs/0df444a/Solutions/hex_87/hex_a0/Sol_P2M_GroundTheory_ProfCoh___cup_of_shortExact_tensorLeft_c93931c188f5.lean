-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorLeft_c93931c188f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:42:15.034725+00:00
-- url     : https://prove2.me/submissions/09f3a77a-7bb9-457d-917a-9acf31418e0d

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
import Theorems.hex_5d.hex_3c.Thm_GroundTheory_ProfCoh_cochainOf_cochainsMap_f
import Theorems.hex_e4.hex_0f.Thm_P2M_GroundTheory_ProfCoh___cohomology__of_lift_f83686eacb56
import Theorems.hex_56.hex_b2.Thm_GroundTheory_ProfCoh_exists_cocycle_map_f_eq_d
import Theorems.hex_fc.hex_1d.Thm_GroundTheory_GroupCoh_d_cupCochain
import Theorems.hex_c6.hex_9e.Thm_GroundTheory_GroupCoh_tensorHom_cupCochain
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (B : Rep.{u} k G) [IsDiscreteRep B]
variable {B}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hS : S.ShortExact)
    (hSB : (S.map (tensorLeft B)).ShortExact) {p p' q n n' : ℕ} (hp : p + 1 = p')
    (hn : n + 1 = n') (h : q + p = n) (h' : q + p' = n') (y : cohomology B q)
    (x : cohomology S.X₃ p) :
    δ hSB n n' hn (cup h y x) = (-1 : k) ^ q • cup h' y (δ hS p p' hp x) := by
  subst hp hn
  obtain ⟨x₃, rfl⟩ := cohomologyπ_surjective S.X₃ p x
  obtain ⟨y, rfl⟩ := cohomologyπ_surjective B q y
  have := hS.epi_g
  obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective ((cochainsMap S.g).f p)).1 inferInstance
    (cocycleι S.X₃ p x₃)
  obtain ⟨x₁, hx₁⟩ := exists_cocycle_map_f_eq_d hS (p + 1) x₃ x₂ hx₂
  have hx₂' : (fun σ => S.g.hom (cochainOf S.X₂ x₂ σ)) = cochainOf S.X₃ (cocycleι S.X₃ p x₃) :=
    congrArg (cochainOf S.X₃) hx₂
  have hx₁' : (fun σ => S.f.hom (cochainOf S.X₁ (cocycleι S.X₁ (p + 1) x₁) σ)) =
      (inhomogeneousCochains.d S.X₂ p).hom (cochainOf S.X₂ x₂) :=
    (congrArg (cochainOf S.X₂) hx₁).trans (cochainOf_d x₂)
  rw [δ_cohomologyπ_of_lift hS rfl x₃ x₂ hx₂ x₁ hx₁, cup_cohomologyπ, cup_cohomologyπ,
    ← map_smul]
  refine δ_cohomologyπ_of_lift hSB rfl (cupCocycles h y x₃)
    (cupLocallyConstant h (cocycleι B q y) x₂) ?_ ((-1 : k) ^ q • cupCocycles h' y x₁) ?_
  · change (cochainsMap (B ◁ S.g)).f n (cupLocallyConstant h (cocycleι B q y) x₂) =
      cocycleι (B ⊗ S.X₃) n (cupCocycles h y x₃)
    apply cochainOf_injective
    rw [cochainOf_cochainsMap_f, cocycleι_cupCocycles, cochainOf_cupLocallyConstant,
      cochainOf_cupLocallyConstant, ← hx₂']
    funext σ
    rw [← id_tensorHom, tensorHom_cupCochain]
    rfl
  · change (cochainsMap (B ◁ S.f)).f (n + 1)
        (cocycleι (B ⊗ S.X₁) (n + 1) ((-1 : k) ^ q • cupCocycles h' y x₁)) =
      (cochainsComplex (B ⊗ S.X₂)).d n (n + 1) (cupLocallyConstant h (cocycleι B q y) x₂)
    apply cochainOf_injective
    rw [cochainOf_cochainsMap_f, map_smul, cochainOf_smul, cocycleι_cupCocycles,
      cochainOf_cupLocallyConstant, cochainOf_d, cochainOf_cupLocallyConstant, d_cupCochain,
      d_cocycleι, cupCochain_zero_left, zero_add, ← hx₁']
    funext σ
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, ← id_tensorHom, tensorHom_cupCochain]
    rfl
end GroundTheory.ProfCoh
