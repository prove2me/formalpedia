-- Prove2me | solution 1 for GlobalTheory.ConstLie.exists_isPullGt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:25:06.890172+00:00
-- url     : https://prove2.me/submissions/72646d2e-04a5-4501-952e-fc0937ef3d71

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_FormalPoint_val_s_add
import Theorems.hex_2c.hex_47.Thm_P2M_GlobalTheory_ConstTanRed_comp_gt_T_cc023716ebeb
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ConstLie
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory.ConstTan GlobalTheory.FormalPoint
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Sp R)}
namespace GlobalTheory.ConstLie
theorem _root_.solution (ρ : T' ⟶ T) (g : GtPt D T) : ∃ g' : GtPt D T', GtPt.IsPull ρ.left g g' := by
  choose s hs vs using fun χ => exists_gen D.P.isLB (φ' := DegPre.gtφT D T' (ρ ≫ g.b) χ) (ε' := DegPre.gtε)
    (fun U _ f => Finset.prod_congr rfl fun k _ => congrArg (fun q => f q ^ DegPre.gtε k)
      (ConstTanRed.comp_gtφT D ρ g.b _ rfl χ k)) (LB.pullGen D.P.L _ _ (g.s χ) ρ.left)
    (pullGen_isGen _ _ _ _ (g.isGen χ) _)
  have vs' : ∀ χ y J, Good D.P.L y J → val (s χ) (𝟙 _) y J = val (g.s χ) ρ.left y J := fun χ y J hJ => by
    rw [vs χ _ _ y J hJ, val_pull hJ, Category.id_comp]
  refine ⟨⟨ρ ≫ g.b, s, hs, corr_of_val D.P.isLB fun y J hJ => ?_, fun χ χ' => corr_of_val D.P.isLB fun y J hJ => ?_⟩,
    rfl, fun χ => corr_of_val D.P.isLB fun y J hJ => vs χ _ _ y J hJ⟩
  · exact (vs' 0 y J hJ).trans ((val_corr hJ g.s_zero _).trans ((val_one _).trans (val_one _).symm))
  · have e := val_s_add g ρ (z := y) hJ χ χ'
    have c := val_cub D.cub (𝟙 T') hJ (cP D T' χ) (cP D T' χ') (ρ ≫ g.b)
    rw [Category.id_comp, Category.id_comp, Category.id_comp] at c
    refine (val_mul hJ _ _ _).trans (Eq.trans (congrArg₂ (· * ·) (vs' _ y J hJ) c) (e.trans ?_))
    exact ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vs' _ y J hJ) (vs' _ y J hJ))).symm
end GlobalTheory.ConstLie
