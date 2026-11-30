-- Prove2me | solution 1 for GlobalTheory.UnifCoord.ptHom_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:45.805405+00:00
-- url     : https://prove2.me/submissions/27fa7791-6881-4ed4-951e-16dfec898b66

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIsoAppLEOfOpensRange
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqPtHomOfIsLocalRing
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
import Theorems.hex_53.hex_c0.Thm_GlobalTheory_UnifCoord_top_le_ptHom_preimage_iff
import Theorems.hex_93.hex_c7.Thm_GlobalTheory_UnifCoord_eq_zero_and_ne_zero
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeierstrassCurve
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.UnifCoord
open Filter Topology
namespace GlobalTheory.UnifCoord
theorem _root_.solution {R : Type} [CommRing R] (W : WeierstrassCurve R) (f : R →+* ℂ)
    (P : Fin 3 → ℂ) (hP : IsUnimodularSol (W.map f) P) :
    P 2 = 0 ↔ ptHom W f P hP = spMap f ≫ zero W := by
  rw [SpecMap_zero]
  constructor
  · intro h2
    obtain ⟨h0, h1⟩ := eq_zero_and_ne_zero hP h2
    rw [← ptHom_smul W f ![0, 1, 0] (isUnimodularSol_zero _) (isUnit_iff_ne_zero.2 h1)]
    refine ptHom_congr W _ _ _ rfl ?_ _
    ext i
    fin_cases i <;> simp [h0, h2]
  · intro e
    by_contra h2
    have := (top_le_ptHom_preimage_iff W f P hP 2).2 h2
    rw [e, top_le_ptHom_preimage_iff] at this
    exact this rfl
end GlobalTheory.UnifCoord
