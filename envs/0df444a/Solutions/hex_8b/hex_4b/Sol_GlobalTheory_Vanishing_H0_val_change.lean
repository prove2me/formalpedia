-- Prove2me | solution 1 for GlobalTheory.Vanishing.H0.val_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:06:36.933576+00:00
-- url     : https://prove2.me/submissions/b9365952-ecf4-4949-8707-9f1f8253d6c9

import Mathlib
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
variable {k k' : Type} [CommRing k] [CommRing k'] {Y T : Scheme.{0}}
open GlobalTheory.Vanishing.H0
variable {p : Y ⟶ Sp k} {B : LB Y} {O O' : Y.Opens}
variable {R : Type} [CommRing R]
namespace GlobalTheory.Vanishing.H0
theorem _root_.solution (x : Sp R ⟶ Y) (i j : B.ι) (hO : ⊤ ≤ x ⁻¹ᵁ O) (hi : ⊤ ≤ x ⁻¹ᵁ B.U i)
    (hj : ⊤ ≤ x ⁻¹ᵁ B.U j) (f : H0 p B O) : val x i hO hi f =
      evalPt x (B.U i ⊓ B.U j) (le_preimage_inf hi hj) (B.g i j).val * val x j hO hj f := by
  have e := congrArg (evalPt x (O ⊓ B.U i ⊓ B.U j) (le_preimage_inf (le_preimage_inf hO hi) hj)) (coord_rel (L := B)
    f i j inf_le_left (inf_le_inf_right _ inf_le_left) (inf_le_inf_right _ inf_le_right))
  rwa [map_mul, evalPt_res x _ (le_preimage_inf hO hi), evalPt_res x _ (le_preimage_inf hi hj),
    evalPt_res x _ (le_preimage_inf hO hj)] at e
end GlobalTheory.Vanishing.H0
