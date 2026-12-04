-- Prove2me | solution 1 for GlobalTheory.GenRatio.pullsToMul_gs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:36.295574+00:00
-- url     : https://prove2.me/submissions/0acd1017-c7ae-442b-9ee6-a31f538eed7d

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_SecGlue_gs_appLE
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
variable {Y V s₀ w₀ w₁}
namespace GlobalTheory.GenRatio
theorem _root_.solution {A : Type} [CommRing A] {χ : Sp A ⟶ Y.X} {t : SAB H (Sp A)} (m : SABMap t Y.t χ)
    (L : RigLB t.G) (hL : L = t.PP) (w₂ : LB.Iso L.L (Y.t.PP.L.pull m.φ)) (hw : IsRigIso m.cm L Y.t.PP w₂)
    (σ : Out.H0 L.L 1) (θ' : LB.Sec L.L) (θ : LB.Sec t.PP.L) (hσ : SectionOfLineBundleOne σ θ') (hθ : HEq θ θ') (r : A)
    (h : GlobalTheory.ThetaUnit.PullsToMul t.G.hom m.φ w₂ (Y.t.G.hom ⁻¹ᵁ V) s₀ r σ) :
    ∃ w, RigIso m w ∧ ∀ (Z : Scheme.{0}) (q : Z ⟶ t.G.left) (p : Z) j k,
      m.φ (q p) ∈ Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j → q p ∈ t.PP.L.U k →
      gs (q ≫ m.φ) p _ (s₀ j) = (gw w q p j k).val * (Geo.Tor.cst (q ≫ t.G.hom) p r * gs q p _ (θ.f k)) := by
  subst hL
  obtain rfl := eq_of_heq hθ
  refine ⟨w₂, hw, fun Z q p j k a b => ?_⟩
  have c₂ : q p ∈ (LB.div (Y.t.PP.L.pull m.φ) t.PP.L).U (fun _ => j, k) := ⟨mem_pull.2 a.2, b⟩
  have c₃ : q p ∈ LB.wchart t.PP.L (fun _ : Fin 1 => 𝟙 t.G.left) (fun _ => k) := Set.mem_iInter.2 fun _ => b
  have hp : q p ∈ m.φ ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j) ⊓
      ((LB.div (Y.t.PP.L.pull m.φ) t.PP.L).U (fun _ => j, k) ⊓
        LB.wchart t.PP.L (fun _ : Fin 1 => 𝟙 t.G.left) (fun _ => k)) := ⟨a, c₂, c₃⟩
  have e := congrArg (gs q p _) (h j k _ inf_le_left (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
  have le : LB.wchart t.PP.L (fun _ : Fin 1 => 𝟙 t.G.left) (fun _ => k) ≤ t.PP.L.U k :=
    fun y hy => Set.mem_iInter.1 hy 0
  rw [gs_appLE m.φ _ _ _ q p hp, gs_mul q p _ hp, gs_mul q p _ hp, gs_constFn _ _ q p hp, _root_.mul_assoc] at e
  refine e.trans (congrArg₂ (· * ·) ((gs_res q p _ hp _).trans (gs_unit q p _ c₂ _))
    (congrArg _ ((gs_res q p _ hp _).trans ?_)))
  exact (congrArg (gs q p _) (hσ (fun _ => k) le)).trans (gs_res q p _ c₃ _)
end GlobalTheory.GenRatio
