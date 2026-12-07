-- Prove2me | solution 1 for GlobalTheory.RelCotAb.relCot_isFibreMetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:43:06.719227+00:00
-- url     : https://prove2.me/submissions/50d56799-58bb-42d8-89b8-0cf658fbcf6c

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Definitions.hex_aa.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartSectionTrivialisationStatement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFibreMetric
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Adelic_projSys_form_eq
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_bd.hex_19.Thm_GlobalTheory_Conormal_IsChart_d_surjective
import Theorems.hex_46.hex_b3.Thm_GlobalTheory_Conormal_exists_isChart
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_11.hex_d4.Thm_GlobalTheory_Met_IsConj_form_eq
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_Met_form_eq
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_00.hex_98.Thm_GlobalTheory_T_period_chart_section_trivialisation
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelCotAb
namespace GlobalTheory.RelCotAb
theorem _root_.solution : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) (D : ℕ) (A : Over S) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∃ φ : (Scheme.Modules.pullback A.hom).obj (omega A) ≅ relCot A.hom, ∀ (w : VMetric p (omega A) g) (σ : k →+* ℂ), ∀ (c : AlgChart p σ D) (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ), IsPeriodChart w c τ ex → IsFibreMetric ((w.pull A.hom rfl).map φ) c.e.target τ ex := by
  intro k _ S p D A _ g hA hs
  haveI := hA.proper
  refine ⟨GlobalTheory.RelCotAb.relCotIso A, fun w σ c τ ex H P hP W F F' hx => ?_⟩
  obtain ⟨v, z⟩ := P
  have hv : v ∈ c.e.target := hP.1
  obtain ⟨h₁, -, -, -, hmet⟩ := H.2.2 v hv
  have hy : Points.PtsOver.map A.hom rfl _ (ex (v, z)) = c.e.symm v := Subtype.ext (h₁ z)
  have hpick := (w.met σ).isVB.mem_pick (c.e.symm v)
  obtain ⟨U, W₁, hxU, hle, ch⟩ := GlobalTheory.Conormal.exists_isChart (GlobalTheory.LieVB.sec_hom η[A]) (mem_ptsIn.1 hpick)
  let c₀ : GlobalTheory.VB.Chart (omega A) g := ⟨U, _, ((w.met σ).isVB.pick (c.e.symm v)).isFrame.res hle⟩
  choose h hh using fun a => ch.d_surjective (GlobalTheory.LieVB.sec_hom η[A]) (c₀.e a)
  have hU : c.e.symm v ∈ ptsIn p σ U := mem_ptsIn.2 hxU
  let C : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i a => cot ex W₁ (h a) v i
  have hG : (w.met σ).G c₀ (c.e.symm v) = HermFrame.chg C ((2 : ℂ) • imPart τ v) := by
    ext a b
    rw [← (w.met σ).form_frame c₀ hU, ← hh, ← hh, HermFrame.chg_apply]
    exact hmet U W₁ ch.le _ _ hU
  have hK := GlobalTheory.T.period_chart_section_trivialisation k S p D A g w σ c τ ex H v z hv c₀ W₁ ch.le h (fun a => (hh a).symm) hU
  have hyc : Points.PtsOver.map A.hom rfl _ (ex (v, z)) ∈ ptsIn p σ c₀.U := hy ▸ hU
  have hxc : ex (v, z) ∈ ptsIn _ σ (c₀.pull w.isVB A.hom).U := hyc
  change (((w.met σ).pull A.hom rfl).map (GlobalTheory.RelCotAb.relCotIso A)).form _ _ _ = _
  rw [Met.form_eq _ ((c₀.pull w.isVB A.hom).map (GlobalTheory.RelCotAb.relCotIso A)) hxc _ _ hx,
    Met.map_G _ _ (c₀.pull w.isVB A.hom) hxc, Met.pull_G _ _ _ c₀ hyc, hy, hG, HermFrame.form_chg, hK W F hx,
    hK W F' hx]
end GlobalTheory.RelCotAb
