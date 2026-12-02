-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh___cup_of_shortExact_tensorRight_f4e6602771dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:42:46.107052+00:00
-- url     : https://prove2.me/submissions/2b13cf6f-0f29-4998-a779-00424bc22391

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
    (hSB : (S.map (tensorRight B)).ShortExact) {p p' q n n' : ℕ} (hp : p + 1 = p')
    (hn : n + 1 = n') (h : p + q = n) (h' : p' + q = n') (x : cohomology S.X₃ p)
    (y : cohomology B q) :
    δ hSB n n' hn (cup h x y) = cup h' (δ hS p p' hp x) y := by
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
  rw [δ_cohomologyπ_of_lift hS rfl x₃ x₂ hx₂ x₁ hx₁, cup_cohomologyπ, cup_cohomologyπ]
  refine δ_cohomologyπ_of_lift hSB rfl (cupCocycles h x₃ y)
    (cupLocallyConstant h x₂ (cocycleι B q y)) ?_ (cupCocycles h' x₁ y) ?_
  · change (cochainsMap (S.g ▷ B)).f n (cupLocallyConstant h x₂ (cocycleι B q y)) =
      cocycleι (S.X₃ ⊗ B) n (cupCocycles h x₃ y)
    apply cochainOf_injective
    rw [cochainOf_cochainsMap_f, cocycleι_cupCocycles, cochainOf_cupLocallyConstant,
      cochainOf_cupLocallyConstant, ← hx₂']
    funext σ
    rw [← tensorHom_id, tensorHom_cupCochain]
    rfl
  · change (cochainsMap (S.f ▷ B)).f (n + 1) (cocycleι (S.X₁ ⊗ B) (n + 1) (cupCocycles h' x₁ y)) =
      (cochainsComplex (S.X₂ ⊗ B)).d n (n + 1) (cupLocallyConstant h x₂ (cocycleι B q y))
    apply cochainOf_injective
    rw [cochainOf_cochainsMap_f, cocycleι_cupCocycles, cochainOf_cupLocallyConstant, cochainOf_d,
      cochainOf_cupLocallyConstant, d_cupCochain, d_cocycleι, cupCochain_zero_right, smul_zero,
      add_zero, ← hx₁']
    funext σ
    rw [← tensorHom_id, tensorHom_cupCochain]
    rfl
end GroundTheory.ProfCoh
