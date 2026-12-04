-- Prove2me | solution 1 for GlobalTheory.ArcFrame.arcBasis_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:46:36.285437+00:00
-- url     : https://prove2.me/submissions/864c95b9-87ab-4648-a0eb-facf09d47076

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcBasisBaseChange
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_22.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsArcFr
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFrameChangeByConstantsStatement
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_11.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstantIntegralArcFrames
import Theorems.hex_5f.hex_1b.Thm_GlobalTheory_ArcFrame_eig_prodPts
import Theorems.hex_8c.hex_4e.Thm_GlobalTheory_ArcFrame_existsUnique_change
import Theorems.hex_a6.hex_a9.Thm_GlobalTheory_ArcBasisIndep_isTangent_prodPts
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_Diag_isLieComb_iff
import Theorems.hex_9d.hex_e1.Thm_GlobalTheory_LieEigen_isTangent_prodPts
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_T_exists_unique_constant_tangent_vectors_along_arc
import Theorems.hex_d7.hex_7e.Thm_GlobalTheory_T_lieImg_iff_isLieComb_of_gtComb
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts
  GlobalTheory.GoodTransfer
open GlobalTheory GlobalTheory.ArcFrame
open Matrix GlobalTheory.LieEigen MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace GlobalTheory.ArcFrame
theorem _root_.solution (hG : Out.GlobalFnsSt) {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] {b : O →+* A} {a : ArcIn Dw l β A b} {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
    {ρ : (E →+* ℂ) → (𝓞 E →+* A)} {e e' : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A)}
    (h : ArcBasis W ρ e) (k : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) A)
    (hk : ∀ τ, IsUnit (k τ).det) (he : ∀ τ i, GtComb (k τ i) (e τ) (e' τ i)) :
    ArcBasis W ρ e' ∧ ∀ τ i, GtTanR (e' τ i) := by
  obtain ⟨v, hi, hb⟩ := h
  have := W.t.semi.smooth
  let k' : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) (PowerSeries A) :=
    fun τ => (k τ).map (PowerSeries.C (R := A))
  have hk' : ∀ τ, IsUnit (k' τ).det := fun τ => by
    have := (hk τ).map (PowerSeries.C (R := A))
    rwa [RingHom.map_det] at this
  have ht : ∀ τ i, IsTangent (v τ i) := fun τ i => ((hb τ).1 i).1
  have img : ∀ τ i, LieImg W (e' τ i) (prodPts (k' τ i) (v τ)) := fun τ i =>
    (GlobalTheory.T.lieImg_iff_isLieComb_of_gtComb hG E H Dw l Xo c O β Y A b a χ W _ _ (e τ) _ (v τ) _ (hi τ) (he τ i)).2
      ((Chart.isLieComb_iff _ _ _).2 rfl)
  refine ⟨⟨_, img, fun τ => ⟨fun i => ⟨isTangent_prodPts (ht τ) _, fun x => ?_⟩, fun w hw hw' => ?_⟩⟩, fun τ i =>
    ((GlobalTheory.T.exists_unique_constant_tangent_vectors_along_arc hG E H Dw l Xo c O β Y A b a χ W _).2 _ (img τ i)).2 (isTangent_prodPts (ht τ) _)⟩
  · exact eig_prodPts W.t.act (ht τ) x _ (fun j => ((hb τ).1 j).2 x) _
  · exact existsUnique_change (ht τ) (k' τ) (hk' τ) ((hb τ).2 w hw hw')
end GlobalTheory.ArcFrame
