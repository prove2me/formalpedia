-- Prove2me | solution 1 for GlobalTheory.DoubleCosetMeasure.orbital_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:44:18.98135+00:00
-- url     : https://prove2.me/submissions/3f6472d0-71e3-4f04-927f-bc01999fbe2f

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBigCellHaarDensityConstantStatement
import Definitions.hex_7d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstantStatement
import Definitions.hex_64.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselDoubleCosetMeasureBigCellEq
import Theorems.hex_18.hex_69.Thm_GlobalTheory_DoubleCosetMeasure_map_inv_prod
import Theorems.hex_bc.hex_b9.Thm_Formalism_FourierDecayAlt_P_B2x1_invM_meas
import Theorems.hex_8f.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_invM_meas
import Theorems.hex_ca.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x9_invM_meas
import Theorems.hex_f8.hex_51.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_invM_meas
import Theorems.hex_b1.hex_9e.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_mulM_meas
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_c8.hex_df.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_first_coordinate_map_measurable
import Theorems.hex_d7.hex_83.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_swap_meas
import Theorems.hex_f8.hex_59.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_invM_meas
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_Tube_comp
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal NNReal
open GlobalTheory GlobalTheory.DoubleCosetMeasure
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RankOneEmbeddings
variable {k r : ℕ}
attribute [local fun_prop] In.mulM_meas R1.invM_meas In.sgF_meas
namespace GlobalTheory.DoubleCosetMeasure
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {μW μN μW' : Measure (Mt k r)}
    [SFinite μW] [SFinite μN] [SFinite μW']
    (hW : B.IsHaarOn (UWset k r z) μW) (hW' : B.IsHaarOn (UWset k r z') μW') (hN : B.IsHaarOn (Nset k r) μN)
    (hc : ∀ h ∈ UWset k r z, μN.map (conjM h) = μN) (hc' : ∀ h ∈ UWset k r z', μN.map (conjM h) = μN)
    (g : Mt k r) (f : Mt k r → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p : B.SS k r, f (In.sgF (p, g)) ∂((μW.prod μN).prod (μW'.prod μN)) =
      ∫⁻ p, f (act2 (Matrix.of g) p) ∂((muProd μW μN).prod (muProd μW' μN)) := by
  let Δ : Mt k r × Mt k r → ℝ≥0∞ := fun ab => f (B2.mulM (B2.mulM (ab.1, g), ab.2))
  have hΔ : Measurable Δ := by
    show Measurable fun ab : Mt k r × Mt k r => f (B2.mulM (B2.mulM (ab.1, g), ab.2))
    fun_prop
  have hi := (R1.invM_meas (k := k) (r := r))
  have hm := (In.first_coordinate_map_measurable (k := k) (r := r))
  have r1 : ∫⁻ p : B.SS k r, f (In.sgF (p, g)) ∂((μW.prod μN).prod (μW'.prod μN)) =
      ∫⁻ p : B.SS k r, Δ (Prod.map B2.invM id (Prod.map In.m1 In.m1 p)) ∂((μW.prod μN).prod (μW'.prod μN)) := by
    refine lintegral_congr fun p => congrArg f ?_
    show (Matrix.of p.1.1 : Mat k r)⁻¹ * (Matrix.of p.1.2 : Mat k r)⁻¹ * (Matrix.of g : Mat k r) *
        Matrix.of p.2.2 * Matrix.of p.2.1 =
      ((Matrix.of p.1.2 : Mat k r) * Matrix.of p.1.1)⁻¹ * (Matrix.of g : Mat k r) *
        ((Matrix.of p.2.2 : Mat k r) * Matrix.of p.2.1)
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc _ (Matrix.of p.2.2 : Mat k r)]
  have r2 : ∫⁻ p, f (act2 (Matrix.of g) p) ∂((muProd μW μN).prod (muProd μW' μN)) =
      ∫⁻ p, Δ (Prod.map id B2.invM p) ∂(((μW.prod μN).map B2.mulM).prod ((μW'.prod μN).map B2.mulM)) := rfl
  rw [r1, r2, ← lintegral_map (f := fun p => Δ (Prod.map B2.invM id p)) (hΔ.comp (hi.prodMap measurable_id))
      (hm.prodMap hm), ← Measure.map_prod_map _ _ hm hm, In.swap_meas hW hc, In.swap_meas hW' hc',
    ← lintegral_map hΔ (hi.prodMap measurable_id), ← lintegral_map hΔ (measurable_id.prodMap hi),
    ← Measure.map_prod_map _ _ hi measurable_id, ← Measure.map_prod_map _ _ measurable_id hi,
    map_inv_prod hW hN hc, map_inv_prod hW' hN hc', Measure.map_id, Measure.map_id]
end GlobalTheory.DoubleCosetMeasure
