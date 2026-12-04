-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCohomologyMap_compactCup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:35.517078+00:00
-- url     : https://prove2.me/submissions/27775bda-ccb9-41a5-b3ed-29ad14a13ef1

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_30.hex_80.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupNat
import Theorems.hex_c6.hex_f0.Thm_GroundTheory_ProfCoh_LeibnizPairing_homologyMap_homology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A A' B C C' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B] [IsDiscreteRep C]
  [IsDiscreteRep C'] {Aᵥ A'ᵥ Cᵥ C'ᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)]
  [∀ v, IsDiscreteRep (A'ᵥ v)] [∀ v, IsDiscreteRep (Cᵥ v)] [∀ v, IsDiscreteRep (C'ᵥ v)]
  {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v} {a' : ∀ v, Rep.res (φ v).toMonoidHom A' ⟶ A'ᵥ v}
  {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v} {c' : ∀ v, Rep.res (φ v).toMonoidHom C' ⟶ C'ᵥ v}
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (μᵥ : ∀ v, Aᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
    (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
      resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ μᵥ v)
    (g : C ⟶ C') (gᵥ : ∀ v, Cᵥ v ⟶ C'ᵥ v)
    (hg : ∀ v, c v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ c' v)
    (hμ' : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map (μ ≫ g) ≫ c' v =
      resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ (μᵥ v ≫ gᵥ v))
    {r s n : ℕ} (h : r + s = n) (x : compactCohomology φ A Aᵥ a r) (y : cohomology B s) :
    (compactCohomologyMap φ g gᵥ hg n).hom (compactCup φ μ μᵥ hμ h x y) =
      compactCup φ (μ ≫ g) (fun v => μᵥ v ≫ gᵥ v) hμ' h x y := by
  refine LeibnizPairing.homologyMap_homology (compactCupLeibniz φ μ μᵥ hμ)
    (compactCupLeibniz φ (μ ≫ g) (fun v => μᵥ v ≫ gᵥ v) hμ') (compactCochainsMap φ g gᵥ hg) ?_ h x y
  intro r s n h p z
  revert p
  intro (p : (cochainsComplex A).X r × shiftNegOneX (piComplex fun v => cochainsComplex (Aᵥ v)) r)
  obtain ⟨x0, b⟩ := p
  refine Prod.ext ?_ ?_
  · apply cochainOf_injective
    rfl
  · cases r with
    | zero =>
      cases n with
      | zero => rfl
      | succ m =>
        change ((piMap fun v => cochainsMap (gᵥ v)).f m).hom 0 = 0
        exact map_zero _
    | succ r =>
      cases n with
      | zero => rfl
      | succ m =>
        revert b
        intro (b : (piComplex fun v => cochainsComplex (Aᵥ v)).X r)
        refine funext fun v => ?_
        apply cochainOf_injective
        rfl
end GroundTheory.ProfCoh
