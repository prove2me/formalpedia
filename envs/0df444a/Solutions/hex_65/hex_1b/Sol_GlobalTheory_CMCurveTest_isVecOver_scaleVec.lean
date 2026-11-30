-- Prove2me | solution 1 for GlobalTheory.CMCurveTest.isVecOver_scaleVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:24.235035+00:00
-- url     : https://prove2.me/submissions/359c8535-85fd-43b9-80af-9235ffb06d69

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.CMCurveTest
variable {R : Type} [CommRing R]
namespace GlobalTheory.CMCurveTest
theorem _root_.solution {R' : Type} [CommRing R'] {f : R →+* R'} {A : Over (Sp R)} {A' : Over (Sp R')}
    {φ : A'.left ⟶ A.left} {v : epsR R ⟶ A} {v' : epsR R' ⟶ A'} (h : IsVecOver f φ v v') (c : R) :
    IsVecOver f φ (scaleVec c v) (scaleVec (f c) v') := by
  change (spMap (epsScaleR (f c)) ≫ v'.left) ≫ φ = spMap (Chart.dualMapR f) ≫ spMap (epsScaleR c) ≫ v.left
  rw [Category.assoc, h, ← Category.assoc, ← Category.assoc]
  congr 1
  refine (spMap_comp_spMap _ _).trans (Eq.trans ?_ (spMap_comp_spMap _ _).symm)
  congr 1
  ext a <;> simp [Chart.dualMapR, epsScaleR, TrivSqZeroExt.algebraMap_eq_inl]
end GlobalTheory.CMCurveTest
