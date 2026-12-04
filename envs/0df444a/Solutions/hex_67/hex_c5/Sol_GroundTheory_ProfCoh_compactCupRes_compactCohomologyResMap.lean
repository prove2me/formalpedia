-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCupRes_compactCohomologyResMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:42:56.703602+00:00
-- url     : https://prove2.me/submissions/87627c89-ad5a-456a-9758-c6f78878702e

import Mathlib
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Theorems.hex_13.hex_b6.Thm_GroundTheory_ProfCoh_LeibnizPairing_homology_homologyMap
import Theorems.hex_58.hex_e6.Thm_GroundTheory_ProfCoh_cupCochain_naturality
import Theorems.hex_8a.hex_eb.Thm_GroundTheory_ProfCoh_resFunctor_map_naturality
import Theorems.hex_94.hex_58.Thm_GroundTheory_ProfCoh_compactCupRes_eq_homology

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
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {A A' B B' C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B]
  [IsDiscreteRep B'] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C) (g : A' ⟶ A)
    (f : B ⟶ B') (hμ : (g ⊗ₘ 𝟙 B) ≫ μ = (𝟙 A' ⊗ₘ f) ≫ μ') {r s n : ℕ} (h : r + s = n)
    (y : compactCohomologyRes φ A' r) (x : cohomology B s) :
    compactCupRes φ μ h ((compactCohomologyResMap φ g r).hom y) x =
      compactCupRes φ μ' h y ((cohomologyMap f s).hom x) := by
  rw [compactCupRes_eq_homology, compactCupRes_eq_homology]
  refine (LeibnizPairing.homology_homologyMap (compactCupResLeibniz φ μ')
    (compactCupResLeibniz φ μ) (compactCochainsResMap φ g) (cochainsMap f) ?_ h y x).symm
  intro r s n h p z
  revert p
  intro (p : (cochainsComplex A').X r ×
    shiftNegOneX (piComplex fun v => cochainsComplex (Rep.res (φ v).toMonoidHom A')) r)
  obtain ⟨x0, b⟩ := p
  refine Prod.ext ?_ ?_
  · apply cochainOf_injective
    funext σ
    exact cupCochain_naturality μ μ' g f hμ h (cochainOf _ x0) (cochainOf _ z) σ
  · cases r with
    | zero => rfl
    | succ r =>
      cases n with
      | zero => rfl
      | succ m =>
        revert b
        intro (b : (piComplex fun v => cochainsComplex (Rep.res (φ v).toMonoidHom A')).X r)
        refine funext fun v => ?_
        apply cochainOf_injective
        funext σ
        exact cupCochain_naturality ((Rep.resFunctor (φ v).toMonoidHom).map μ)
          ((Rep.resFunctor (φ v).toMonoidHom).map μ') ((Rep.resFunctor (φ v).toMonoidHom).map g)
          ((Rep.resFunctor (φ v).toMonoidHom).map f)
          (resFunctor_map_naturality (φ v).toMonoidHom μ μ' g f hμ) (show r + s = m by omega)
          (cochainOf _ (b v)) (fun τ => cochainOf B z (⇑(φ v).toMonoidHom ∘ τ)) σ
end GroundTheory.ProfCoh
