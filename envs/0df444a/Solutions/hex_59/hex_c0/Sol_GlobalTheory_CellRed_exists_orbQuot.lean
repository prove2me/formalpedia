-- Prove2me | solution 1 for GlobalTheory.CellRed.exists_orbQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:39:46.578794+00:00
-- url     : https://prove2.me/submissions/8253d386-b6cf-4516-8e1a-f88fd28487da

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Theorems.hex_62.hex_68.Thm_GlobalTheory_CellRed_continuous_conj
import Theorems.hex_aa.hex_a5.Thm_GlobalTheory_CellRed_haar_conj
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_8d.hex_ee.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_contT
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF
import Theorems.hex_1f.hex_09.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_meas
import Theorems.hex_e7.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_nonneg
import Theorems.hex_44.hex_c1.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_norm
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_50.hex_4b.Thm_GlobalTheory_T_exists_unipotentHaarMeasure_ratio
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_ThA_QuotCut_isOrbQuot_withDensity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellRed
variable {k r : ℕ}
namespace GlobalTheory.CellRed
theorem _root_.solution (L : LocBessel k r) (hκ : L.κN ≠ ⊤) {g : MatKR k r} (hg : g ∈ UH (Hpk k r))
    {μ : Measure (Mt k r)} (h : B.IsHaarOn (C6.Rset g⁻¹) μ) {M : ℝ} (hM : 0 ≤ M)
    (hI : Integrable (fun x => B.gN (Matrix.of x) ^ (-M)) μ) : ∃ ν, IsOrbQuot L g (μ.map (conjM g)) ν := by
  obtain ⟨cN, hN⟩ := GlobalTheory.T.exists_unipotentHaarMeasure_ratio k r
  have := P.Dx2.OrbJ.sigmaF h
  have hu := unit_det hg
  have hθ : Measurable fun p : PairSp k r => P.Dx3.cut μ M p.swap := (P.Dx3.cut_meas M).comp measurable_swap
  refine ⟨_, GlobalTheory.ThA.QuotCut.isOrbQuot_withDensity k r L g _ (fun p => P.Dx3.cut μ M p.swap) cN hN hκ hg
    (haar_conj hg h) hθ (fun p => P.Dx3.cut_nonneg _ _ _) fun p _ h2 _ _ => ?_⟩
  have hact : Measurable fun a : Mt k r => stabAct g (Matrix.of a) p :=
    (P.Dx2.OrbJ.contT g).measurable.comp (measurable_const.prodMk measurable_id)
  refine (integral_map (continuous_conj g).measurable.aemeasurable (hθ.comp hact).aestronglyMeasurable).trans ?_
  rw [← P.Dx3.cut_norm h hM hI p.swap h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have e : g⁻¹ * (g * Matrix.of a * g⁻¹) * g = Matrix.of a := by
    rw [Matrix.mul_assoc g, Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  show B.gN (g⁻¹ * (g * Matrix.of a * g⁻¹) * g * Matrix.of p.2.2) ^ (-M) /
    P.Dx3.Om μ M (g⁻¹ * (g * Matrix.of a * g⁻¹) * g * Matrix.of p.2.2) = _
  rw [e]
  rfl
end GlobalTheory.CellRed
