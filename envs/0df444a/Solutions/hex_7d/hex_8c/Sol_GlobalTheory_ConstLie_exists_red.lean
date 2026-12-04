-- Prove2me | solution 1 for GlobalTheory.ConstLie.exists_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:03.089761+00:00
-- url     : https://prove2.me/submissions/e6885f54-dc4e-474d-a4b8-20598587cbe2

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Theorems.hex_36.hex_dd.Thm_GlobalTheory_ConstLie_exists_tr_up
import Theorems.hex_39.hex_41.Thm_GlobalTheory_ConstLie_Tr_cancel
import Theorems.hex_19.hex_2d.Thm_GlobalTheory_ConstLie_redE_cstE
import Theorems.hex_b9.hex_44.Thm_GlobalTheory_ConstLie_exists_tr
import Theorems.hex_04.hex_4e.Thm_GlobalTheory_ConstLie_exists_level_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_52.hex_04.Thm_GlobalTheory_FormalPoint_IsPointOf_comp_fstG_eq
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_LieCombBaseChange_dualMap_over
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_T_exists_unique_constant_tangent_vectors_along_arc
import Theorems.hex_a2.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_symm
import Theorems.hex_8b.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_trans
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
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
open GlobalTheory GlobalTheory.ConstLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ArcQ GlobalTheory.FormalPoint GlobalTheory.ConstTan
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A]
  [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] {b : O →+* A} {a : ArcIn Dw l β A b}
  {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
variable (hG : GlobalFnsSt)
include hG
namespace GlobalTheory.ConstLie
theorem _root_.solution (w : epsR (PowerSeries A) ⟶ W.t.G) :
    ∃ ν v, LieImg W ν v ∧ redE A ≫ v.left = redE A ≫ w.left := by
  obtain ⟨y, hy⟩ := exists_level_zero W w
  let T : Over (Sp (PowerSeries A)) := Over.mk (redE A ≫ (epsR (PowerSeries A)).hom)
  obtain ⟨ξ, hξ⟩ := TorusCoord.exists_isPointOf (W.P.U.gt 0) (T := T) y (by
    refine Eq.trans (congrArg (y ≫ ·) (Over.w (fstG (Ideal.span {PowerSeries.X}) 0 W.t.G)).symm) ?_
    rw [← Category.assoc, hy, Category.assoc, Over.w]; rfl)
  obtain ⟨ν, hν⟩ := exists_tr_up hG W.spec.1 W.spec.2.1 W.e.toAddEquiv W.spec.2.2.2.2.1 (T := T) (epsR A).hom (by
    have e₁ := LieCombBaseChange.dualMap_over (PowerSeries.C (R := A))
    show _ = (redE A ≫ _) ≫ _
    rw [Category.assoc, ← e₁, ← Category.assoc]
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (redE_cstE A).symm)) ξ
  obtain ⟨v, hv, -⟩ := (GlobalTheory.T.exists_unique_constant_tangent_vectors_along_arc hG E H Dw l Xo c O β Y A b a χ W ν).1
  obtain ⟨g, hg, hp⟩ := exists_tr W hG hv
  have P := Tr.cancel W.spec.1 W.e.surjective hg hν (Over.homMk (redE A) rfl) (redE_cstE A)
  have hc : HasCoords W.P.U.toUnifPre 0 g (redE A) y :=
    ⟨hξ.1.symm.trans P.1, fun x => corr_trans W.P.D.toPre.P.isLB (corr_symm (hξ.2 x)) (P.2 x)⟩
  exact ⟨ν, v, hv, (hp.comp_fstG_eq hc).symm.trans hy⟩
end GlobalTheory.ConstLie
