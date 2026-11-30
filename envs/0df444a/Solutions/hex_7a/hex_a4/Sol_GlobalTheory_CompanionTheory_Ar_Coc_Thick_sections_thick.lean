-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.sections_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:55.032647+00:00
-- url     : https://prove2.me/submissions/077beaec-62ea-4115-a281-c6781e39bc74

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
import Theorems.hex_7a.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_res_res
import Theorems.hex_08.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_sections_of_affine
import Theorems.hex_e0.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_prZ_affine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0) (m : ℕ)
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution : ∀ (X0 : Scheme.{0}) (G : Over X0) (k : Type) [Field k] (x : Sp k ⟶ X0) (m : ℕ)
    (W : (pullback G.hom x).Opens) (f : Γ(Ym G x m, prZ G x m ⁻¹ᵁ W)),
    ∃! c : Fin (m + 1) → Γ(pullback G.hom x, W),
      f = ∑ i, ((prZ G x m).app W).hom (c i) * dltOn G x m _ ^ (i : ℕ) := by
  intro X0 G k _ x m W f
  refine sections_of_affine (prZ G x m) (fun U i => dltOn G x m _ ^ (i : ℕ)) ?_
    (fun U hU f => prZ_affine G x m U hU f) W f
  intro U V h i
  rw [map_pow, dltOn, res_res]
  rfl
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
