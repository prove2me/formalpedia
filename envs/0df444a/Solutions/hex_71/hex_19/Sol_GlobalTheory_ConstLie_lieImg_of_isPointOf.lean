-- Prove2me | solution 1 for GlobalTheory.ConstLie.lieImg_of_isPointOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:52:24.973591+00:00
-- url     : https://prove2.me/submissions/35d61b04-8a35-4d79-a10d-22fb9a54027d

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Theorems.hex_0a.hex_49.Thm_GlobalTheory_ConstLie_Through_genRelR
import Theorems.hex_32.hex_0e.Thm_P2M_GlobalTheory_ConstLie_spMap_comp__3c46dab742c0
import Theorems.hex_90.hex_dc.Thm_GlobalTheory_ConstLie_span_X_ne_top
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_ConstTan_dualMapR_eps
import Theorems.hex_81.hex_22.Thm_GlobalTheory_ConstTan_dualMapR_inl
import Theorems.hex_2b.hex_ed.Thm_GlobalTheory_ConstTan_eq_dualMapR
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_ce.hex_a2.Thm_GlobalTheory_FormalPoint_hasCoords_iff
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open PowerSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] {b : O →+* A} {a : ArcIn Dw l β A b}
  {χ : Sp A⟦X⟧ ⟶ Y.X} {W : Wit Y a χ} {ν : Out.GtPt a.D₀ (epsR A)} {g : Out.GtPt W.P.D.toPre (epsR A⟦X⟧)}
namespace GlobalTheory.ConstLie
theorem _root_.solution (hT : Through W.w W.e (spMap (dualMapR (C (R := A)))) ν g) {v : epsR A⟦X⟧ ⟶ W.t.G}
    (hv : IsPointOf W.P.U.toUnifPre g v) : LieImg W ν v := by
  intro n ρ κ vn h₁ h₂ h₃ h₄ _ h₆ x
  have := isLocalRing_quotient_pow (span_X_ne_top (A := A)) n
  have := isLocalRing_dual (A⟦X⟧ ⧸ Ideal.span {(X : A⟦X⟧)} ^ (n + 1))
  have hκ : κ = ρ.comp (dualMapR (C (R := A))) :=
    (eq_dualMapR ((Ideal.Quotient.mk _).comp C) κ h₃ h₄).trans (eq_dualMapR _ _
      (fun r => (congrArg ρ (dualMapR_inl _ r)).trans (h₁ _)) ((congrArg ρ (dualMapR_eps _)).trans h₂)).symm
  obtain ⟨k₁, k₂⟩ := (hasCoords_iff _ _ _ _ _).1 (hv n _ (spMap ρ) vn h₆)
  rw [hκ, ← spMap_comp']
  exact hT.genRelR W.spec.2.1 (spMap ρ) x (DVR.pullGen_isGen _ _ _ _ ((W.P.U.gt n).t_gen _) vn)
    (fun k => ((TorusCoord.comp_eq_of_left g.b (W.P.U.gt n).pG (spMap ρ) vn k₁.symm).1 _ k).symm)
    fun J hJ => (val_pull hJ _ _ _).trans ((congrArg (fun q => val _ q _ J) (Category.id_comp vn)).trans (k₂ _ _ J hJ))
end GlobalTheory.ConstLie
