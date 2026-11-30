-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.res_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:20:02.451795+00:00
-- url     : https://prove2.me/submissions/ee85e5f2-01b0-4a3c-8c55-4efc65d0a7f5

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans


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
variable {Y Z : Scheme.{0}} (π : Y ⟶ Z) {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution {U V W : Z.Opens} (h : U ≤ V) (h' : V ≤ W) (a : Γ(Z, W)) :
    (Z.presheaf.map (homOfLE h).op).hom ((Z.presheaf.map (homOfLE h').op).hom a) =
      (Z.presheaf.map (homOfLE (h.trans h')).op).hom a := by
  have := Z.presheaf.map_comp (homOfLE h').op (homOfLE h).op
  exact (congrArg (fun q => q.hom a) this).symm
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
