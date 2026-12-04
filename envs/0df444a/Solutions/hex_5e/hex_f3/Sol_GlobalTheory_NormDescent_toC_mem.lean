-- Prove2me | solution 1 for GlobalTheory.NormDescent.toC_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:17.952655+00:00
-- url     : https://prove2.me/submissions/25c8ac96-16e6-4ff8-9d1a-2d064259585c

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_75.hex_da.Thm_GlobalTheory_ArcPull_fracMap_algebraMap
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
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
open GlobalTheory GlobalTheory.NormDescent
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcPull GlobalTheory.TauTwist GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)
namespace GlobalTheory.NormDescent
theorem _root_.solution (k : IntermediateField ℚ ℂ) (r : (FractionRing k)ˣ) :
    toC (Units.map (fracMap (algebraMap k ℂ).injective).toMonoidHom r) ∈ unitsIn k := by
  obtain ⟨a, ha⟩ := (FractionRing.algEquiv k k).symm.surjective r.val
  have ha' : algebraMap k (FractionRing k) a = r.val := ((FractionRing.algEquiv k k).symm.commutes a).symm.trans ha
  show FractionRing.algEquiv ℂ ℂ (fracMap (algebraMap k ℂ).injective r.val) ∈ k
  rw [← ha', fracMap_algebraMap, AlgEquiv.commutes]
  exact a.2
end GlobalTheory.NormDescent
