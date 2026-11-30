-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.ext_aff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:40:18.22228+00:00
-- url     : https://prove2.me/submissions/40ad6cd5-f805-4de7-afff-925e9016e991

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
import Theorems.hex_56.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_le_iSup_aff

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
theorem _root_.solution {U : Z.Opens} (s t : Γ(Z, U))
    (h : ∀ V : Z.Opens, IsAffineOpen V → ∀ hV : V ≤ U,
      (Z.presheaf.map (homOfLE hV).op).hom s = (Z.presheaf.map (homOfLE hV).op).hom t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' Z.sheaf (fun V : {V : Z.Opens // IsAffineOpen V ∧ V ≤ U} => V.1) U
    (fun V => homOfLE V.2.2) (le_iSup_aff U) s t (fun V => h V.1 V.2.1 V.2.2)
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
