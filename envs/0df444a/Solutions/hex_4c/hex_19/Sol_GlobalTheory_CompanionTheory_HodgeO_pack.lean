-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HodgeO.pack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:13:47.878746+00:00
-- url     : https://prove2.me/submissions/9209e31b-4379-421e-b82b-f16dfaa192c7

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeTransport
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeO
namespace GlobalTheory.CompanionTheory.HodgeO
theorem _root_.solution {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) {R' : Type} [CommRing R'] [Algebra R R'] (A' : Over (Sp R'))
    {i : GrpObj A'} (φ : A'.left ⟶ A.left) (hφ : IsGrpPullback A' A (spMap (algebraMap R R')) φ) :
    ∃ (A' : Over (Sp R')) (_ : GrpObj A') (φ : A'.left ⟶ A.left),
      IsPullback φ A'.hom A.hom (spMap (algebraMap R R')) ∧ IsAbelianScheme A' ∧
        SmoothOfRelativeDimension g A'.hom :=
  ⟨A', i, φ, hφ.1, GlobalTheory.PolPull.isAbelianScheme_of_isGrpPullback hA hφ,
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback hφ.1 hg⟩
end GlobalTheory.CompanionTheory.HodgeO
