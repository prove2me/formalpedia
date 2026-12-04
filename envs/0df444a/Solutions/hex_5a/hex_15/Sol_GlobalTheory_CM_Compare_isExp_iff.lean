-- Prove2me | solution 1 for GlobalTheory.CM.Compare.isExp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:43:24.53085+00:00
-- url     : https://prove2.me/submissions/82bf1901-dc24-4ac5-bc18-6fc8802c7138

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Compare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.Compare
theorem _root_.solution {R : Type} [CommRing R] (T : PAT H (Sp R)) (σ : R →+* ℂ) (D : Datum H) {g : ℕ}
    (ty : Fin g → (E →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ)) (e : (Fin g → ℂ) → (Over.mk (spMap σ) ⟶ T.t.G)) :
    IsExp T σ D ty Pe e ↔ LogarithmicDifferentialCharacter.IsExp T.t (spMap σ) D ty Pe e :=
  ⟨fun ⟨a, b, c, d, f, g, h⟩ => ⟨a, c, d, f, g, b, h⟩, fun h => ⟨h.period, h.hol, h.add, h.onto, h.ker, h.lin, h.weil⟩⟩
end GlobalTheory.CM.Compare
