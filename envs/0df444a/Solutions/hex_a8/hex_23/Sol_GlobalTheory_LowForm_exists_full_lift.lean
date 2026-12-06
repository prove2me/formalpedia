-- Prove2me | solution 1 for GlobalTheory.LowForm.exists_full_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:18:45.395575+00:00
-- url     : https://prove2.me/submissions/53da06f4-39d5-4b65-b226-e69b26aaa785

import Mathlib
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartBase
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LevelVectorSizeBounds
import Definitions.hex_a1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGalConjChrEq
import Definitions.hex_79.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGalConjEta
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurComponentsSpan
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsMultIPOfModel
import Definitions.hex_d2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulNormSqLeNormProjApplySqOfSpanningParts
import Definitions.hex_ed.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodScalarOfIsAdelicScalar
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
import Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLift
import Theorems.hex_20.hex_02.Thm_GlobalTheory_LowForm_isConjChars_at
import Theorems.hex_36.hex_b6.Thm_GlobalTheory_LowForm_chr_at
import Theorems.hex_c7.hex_4f.Thm_GlobalTheory_LowForm_isLevelVec_at
import Theorems.hex_91.hex_1f.Thm_GlobalTheory_LowForm_eq_of_low_at
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_fe.hex_b1.Thm_GlobalTheory_BaseScalar_integrableOn_of_isThetaLift
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_LiftLower_e_projH
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1d.hex_3f.Thm_GlobalTheory_Survey_LevelVectorSizeBounds_isLocal_triv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
open GlobalTheory.LiftLower GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.Survey.LevelVectorSizeBounds
open GlobalTheory GlobalTheory.LowForm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
namespace GlobalTheory.LowForm
theorem _root_.solution (hA : AdelicLiftScalar R F) (h : R.Char F) (i : Fin D.R.m) {b : ℝ} (hb : Sizes D i b)
    (ht : PrimeToHost R A.μ0) {σ : D.what₂.LL →+* ℂ} {s : ℂ ≃+* ℂ} (hσ : IsEmbOverK D σ s) {v : (R.MW i σ).Vec}
    (hv : IsExtVec (R.MW i σ) v) {c₀ μ' η' c c₁ H j th} (hd : IsConjDatum R i σ c₀ μ' η' c c₁ H j th) :
    ∃ T : H.H →ₗ[ℂ] (R.HW i σ).H, (∀ x, th x = projH R i σ (T x)) ∧
      ∀ ev, typePart R i σ A.μ0 R.triv ev ≠ ⊥ →
        ∃ l : ℝ, 0 < l ∧ (∀ x ∈ typePart R i σ A.μ0 R.triv ev, T (adjLev R.triv T x) = (l : ℂ) • x) ∧
          mainTerm D i σ - 8 * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Lp D b ≤ Real.log l := by
  have hμ := hd.1
  have hη := hd.2.1
  have hF := hd.2.2.1
  refine hd.2.2.2.elim fun ω a => a.elim fun f₀ a => a.elim fun f a => a.elim fun B a => a.elim fun io a =>
    a.elim fun thP a => ?_
  refine hF.model.elim fun χ' hχ => ?_
  have hH := hχ.2
  rw [← chr_at h i hσ χ' hχ.1] at hH
  have key := hA h i b hb A.μ0 ht σ s hσ R.triv (isLocal_triv R) _ _ _ (isConjChars_at h i hσ hμ hη) ω a.1 B a.2.2.1 f₀ f
    (isLevelVec_at h i σ _ a.2.1) a.2.2.2.1 c hF.coef io a.2.2.2.2.1 (R.νV i A.μ0) (R.fdV i A.μ0) (h.models.νV i A.μ0) _
    (R.B.L i A.μ0).pres.y (R.B.L i A.μ0).pres.reps H hH
  refine key.1.elim fun T hT => ⟨T, fun x => eq_of_low_at h.models.HW hv fun w => ?_, key.2 T hT⟩
  have e1 : (R.HW i σ).e (T x) (fun ρ => w ρ) = thP ((c.ext ∘ₗ H.e).rangeRestrict x) (PiTensorProduct.tprod ℂ w) :=
    funext fun g => (hT x w g).2.trans
      (GlobalTheory.BaseScalar.integrableOn_of_isThetaLift a.2.2.2.2.2.1 x (PiTensorProduct.tprod ℂ w) g).2.symm
  have e2 : (R.HW i σ).e (projH R i σ (T x)) (fun ρ => w ρ) = R.eWf i σ ((R.HW i σ).e (T x) fun ρ => w ρ) :=
    congrArg (fun U : MMap (R.MW i σ) => U fun ρ => w ρ) (e_projH h.models.gW i σ (T x))
  exact (a.2.2.2.2.2.2 x w).trans (e2.trans (congrArg (R.eWf i σ) e1)).symm
end GlobalTheory.LowForm
