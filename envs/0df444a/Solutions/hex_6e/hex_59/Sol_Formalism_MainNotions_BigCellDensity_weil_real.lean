-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.weil_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:37.567149+00:00
-- url     : https://prove2.me/submissions/b9669a67-1582-471d-9b7a-07abe5c0e495

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Theorems.hex_e5.hex_78.Thm_Formalism_MainNotions_BigCellDensity_meas_act
import Theorems.hex_8c.hex_ca.Thm_P2M_Formalism_MainNotions_BigCellDensity_meas_act__89bec981fc13
import Theorems.hex_dd.hex_4a.Thm_Formalism_MainNotions_BigCellDensity_enorm_split
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_9b.hex_1b.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_sub
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_e8.hex_aa.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_neg
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_4d.hex_c9.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_neg
import Theorems.hex_4d.hex_4b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_neg
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_e4.hex_0f.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_mono_0518e9098f47
import Theorems.hex_b8.hex_59.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_neg_09f9430af1eb
import Theorems.hex_f0.hex_3b.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_sub_cd1a92595a42
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel
namespace Formalism.MainNotions.BigCellDensity
theorem _root_.solution {k r : ℕ} (P : Measure (PairSp k r)) (μR : Measure (Mt k r)) [SFinite μR]
    (ν : Measure (PairSp k r)) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hq : ∀ f : PairSp k r → ENNReal, Measurable f →
      ∫⁻ x, f x ∂P = ∫⁻ x, (∫⁻ a, f (stabAct g (Matrix.of a) x) ∂μR) ∂ν)
    (u : PairSp k r → ℝ) (hu : Measurable u) (hi : Integrable u P) :
    (∀ᵐ x ∂ν, Integrable (fun a => u (stabAct g (Matrix.of a) x)) μR) ∧
      Integrable (fun x => ∫ a, u (stabAct g (Matrix.of a) x) ∂μR) ν ∧
      ∫ x, u x ∂P = ∫ x, (∫ a, u (stabAct g (Matrix.of a) x) ∂μR) ∂ν := by
  have hm : ∀ w : PairSp k r → ENNReal, Measurable w →
      Measurable fun x => ∫⁻ a, w (stabAct g (Matrix.of a) x) ∂μR := fun w hw =>
    Measurable.lintegral_prod_right' (hw.comp (meas_act g))
  have hmp : Measurable fun p => ENNReal.ofReal (u p) := ENNReal.measurable_ofReal.comp hu
  have hmm : Measurable fun p => ENNReal.ofReal (-u p) := ENNReal.measurable_ofReal.comp hu.neg
  have eP := hq _ hmp
  have eM := hq _ hmm
  have hle1 : ∀ p, ENNReal.ofReal (u p) ≤ ‖u p‖ₑ := fun p => by rw [enorm_split]; exact le_self_add
  have hle2 : ∀ p, ENNReal.ofReal (-u p) ≤ ‖u p‖ₑ := fun p => by rw [enorm_split]; exact le_add_self
  have hfinP : ∫⁻ x, ENNReal.ofReal (u x) ∂P ≠ ⊤ := ne_top_of_le_ne_top hi.2.ne (lintegral_mono hle1)
  have hfinM : ∫⁻ x, ENNReal.ofReal (-u x) ∂P ≠ ⊤ := ne_top_of_le_ne_top hi.2.ne (lintegral_mono hle2)
  have hApm := hm _ hmp
  have hAmm := hm _ hmm
  have hfinP' := hfinP
  have hfinM' := hfinM
  rw [eP] at hfinP'
  rw [eM] at hfinM'
  have hApfin := ae_lt_top hApm hfinP'
  have hAmfin := ae_lt_top hAmm hfinM'
  have hInt : ∀ᵐ x ∂ν, Integrable (fun a => u (stabAct g (Matrix.of a) x)) μR := by
    filter_upwards [hApfin, hAmfin] with x h1 h2
    refine ⟨(hu.comp (meas_act' g x)).aestronglyMeasurable, ?_⟩
    show ∫⁻ a, ‖u (stabAct g (Matrix.of a) x)‖ₑ ∂μR < ⊤
    simp_rw [enorm_split]
    have hmeas : Measurable (fun a => ENNReal.ofReal (u (stabAct g (Matrix.of a) x))) := hmp.comp (meas_act' g x)
    rw [lintegral_add_left hmeas]
    exact ENNReal.add_lt_top.2 ⟨h1, h2⟩
  have hinner : ∀ᵐ x ∂ν, ∫ a, u (stabAct g (Matrix.of a) x) ∂μR =
      (∫⁻ a, ENNReal.ofReal (u (stabAct g (Matrix.of a) x)) ∂μR).toReal -
        (∫⁻ a, ENNReal.ofReal (-u (stabAct g (Matrix.of a) x)) ∂μR).toReal := by
    filter_upwards [hInt] with x hx
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hx
  have iP := integrable_toReal_of_lintegral_ne_top hApm.aemeasurable hfinP'
  have iM := integrable_toReal_of_lintegral_ne_top hAmm.aemeasurable hfinM'
  refine ⟨hInt, (iP.sub iM).congr (hinner.mono fun x hx => hx.symm), ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, eP, eM, integral_congr_ae hinner,
    integral_sub iP iM, integral_toReal hApm.aemeasurable hApfin, integral_toReal hAmm.aemeasurable hAmfin]
end Formalism.MainNotions.BigCellDensity
