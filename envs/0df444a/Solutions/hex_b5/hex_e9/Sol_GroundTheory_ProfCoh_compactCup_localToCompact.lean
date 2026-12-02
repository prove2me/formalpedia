-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCup_localToCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:41.164142+00:00
-- url     : https://prove2.me/submissions/42bff149-cfe4-4f5d-bce4-e69f2239e9b3

import Mathlib
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
import Definitions.hex_56.hex_e9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeSymmetry
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Theorems.hex_a7.hex_d8.Thm_GroundTheory_ProfCoh_LeibnizPairing_piHomologyIso_hom_pi_homology
import Theorems.hex_f2.hex_e2.Thm_GroundTheory_ProfCoh_cupLeibniz_homology
import Theorems.hex_29.hex_16.Thm_GroundTheory_ProfCoh_homologyMap_piLift_piHomologyIso_hom
import Theorems.hex_13.hex_b3.Thm_GroundTheory_ProfCoh_localRes_cupPairingCochains
import Theorems.hex_a2.hex_1e.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_homology__9333d8f83697


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Cᵥ v)]
  {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
variable (μ : A ⊗ B ⟶ C) (μᵥ : ∀ v, Aᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
  (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
    resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ μᵥ v)
namespace GroundTheory.ProfCoh
theorem _root_.solution {r s n : ℕ} (h : r + s = n) (h' : r + 1 + s = n + 1)
    (ξ : ∀ v, cohomology (Aᵥ v) r) (z : cohomology B s) :
    compactCup φ μ μᵥ hμ h' ((localToCompact φ A Aᵥ a r).hom ξ) z =
      (localToCompact φ C Cᵥ c n).hom (fun v => cupPairing (μᵥ v) h (ξ v)
        ((cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) s).hom z)) := by
  change (compactCupLeibniz φ μ μᵥ hμ).homology h'
      ((mappingCoconeNat.homologyδ (localRes φ A Aᵥ a) r).hom
        ((localCohomologyIso Aᵥ r).inv.hom ξ)) z =
    (mappingCoconeNat.homologyδ (localRes φ C Cᵥ c) n).hom
      ((localCohomologyIso Cᵥ n).inv.hom _)
  refine (LeibnizPairing.coconeLeft_homology_homologyδ (LeibnizPairing.pi fun v => cupLeibniz (μᵥ v))
    (localRes φ B (fun v => Rep.res (φ v).toMonoidHom B) fun _ => 𝟙 _) (cupLeibniz μ)
    (localRes_cupPairingCochains φ μ μᵥ hμ) h h' _ z).trans ?_
  congr 1
  apply (ModuleCat.mono_iff_injective (localCohomologyIso Cᵥ n).hom).1 inferInstance
  rw [hom_apply_hom_apply_of_comp_eq (localCohomologyIso Cᵥ n).inv_hom_id]
  funext v
  refine (LeibnizPairing.piHomologyIso_hom_pi_homology (fun v => cupLeibniz (μᵥ v)) h _ _ v).trans ?_
  refine (cupLeibniz_homology (μᵥ v) h _ _).trans ?_
  exact congrArg₂ (fun p q => cupPairing (μᵥ v) h p q)
    (congrFun (hom_apply_hom_apply_of_comp_eq (localCohomologyIso Aᵥ r).inv_hom_id ξ) v)
    (congrFun (ConcreteCategory.congr_hom (homologyMap_piLift_piHomologyIso_hom _
      (fun v => cochainsMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v))
        (𝟙 (Rep.res (φ v).toMonoidHom B))) s) z) v)
end GroundTheory.ProfCoh
