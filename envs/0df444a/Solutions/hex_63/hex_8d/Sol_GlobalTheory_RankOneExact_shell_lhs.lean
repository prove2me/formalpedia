-- Prove2me | solution 1 for GlobalTheory.RankOneExact.shell_lhs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:20.574758+00:00
-- url     : https://prove2.me/submissions/bec31ac6-a633-424a-a019-2ae15925f716

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Definitions.hex_49.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarVolumeThinTubeUnitaryProductAsymptoticStatement
import Definitions.hex_5b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbabilityStatement
import Definitions.hex_a0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstant
import Theorems.hex_88.hex_5e.Thm_GlobalTheory_RankOneExact_shell_meas
import Theorems.hex_76.hex_d5.Thm_GlobalTheory_RankOneExact_herm_isometry
import Theorems.hex_f2.hex_29.Thm_GlobalTheory_RankOneExact_herm_last
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_ef.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_exists
import Theorems.hex_98.hex_44.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_shell_meas
import Theorems.hex_81.hex_9c.Thm_Formalism_FourierDecayAlt_P_opposite_weyl_subgroup_closed
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_0d.Thm_GlobalTheory_BesselFrame_frame_exists
import Theorems.hex_75.hex_b8.Thm_GlobalTheory_MatHaar_lmulQ_cont
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_TubeDeriv_Jet_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RankOneExact
open Formalism.FourierDecayAlt.B2 (embWb UWb zWeight)
open Formalism.FourierDecayAlt.P.RankOneEmbeddings.Wb
variable {k r : ℕ}
namespace GlobalTheory.RankOneExact
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {μb : Measure (Mt k r)}
    (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z')
    (hb : Formalism.FourierDecayAlt.B.IsHaarOn (UWb k r) μb) (t : ℝ) :
    μb (shell k r z z' (Tz k r z * Tz k r z' * t)) =
      μb {m | |‖m (wI k r (Fin.last k)) (wI k r (Fin.last k))‖ ^ 2 - 1| ≤ t} := by
  obtain ⟨g, hg, -⟩ := GlobalTheory.BesselFrame.frame_exists k r z hz hT
  obtain ⟨g', hg', -⟩ := GlobalTheory.BesselFrame.frame_exists k r z' hz' hT'
  have hf : IsFrameW k r z g := hg
  have hf' : IsFrameW k r z' g' := hg'
  have hcl := Formalism.FourierDecayAlt.P.opposite_weyl_subgroup_closed k r
  have hgm : g ∈ UWb k r := ⟨hf.1, hf.2.1⟩
  have hgm' : g' ∈ UWb k r := ⟨hf'.1, hf'.2.1⟩
  have hml : Measurable (lmulM g : Mt k r → Mt k r) := (GlobalTheory.MatHaar.lmulQ_cont g).measurable
  have hmr : Measurable (Formalism.FourierDecayAlt.B.rmulF g'⁻¹ : Mt k r → Mt k r) := by
    refine Continuous.measurable ?_
    exact (continuous_id (X := Mat k r)).matrix_mul (continuous_const (y := g'⁻¹))
  conv_lhs => rw [← hb.left g hgm, Measure.map_apply hml (shell_meas _ _ _), ← hb.right _ (hcl.inv_mem _ hgm'),
    Measure.map_apply hmr (hml (shell_meas _ _ _))]
  congr 1
  ext m
  show |Complex.normSq (herm (Hpk k r) ((g * (Matrix.of m * g'⁻¹)) *ᵥ z') z) - Tz k r z * Tz k r z'| ≤ _ ↔ _
  have e1 : g'⁻¹ *ᵥ z' = ((Real.sqrt (Tz k r z') : ℝ) : ℂ) • bvec (wI k r (Fin.last k)) := by
    conv_lhs => rw [← hf'.2.2]
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (hcl.unit _ hgm'), one_mulVec]
  have e2 : herm (Hpk k r) ((g * (Matrix.of m * g'⁻¹)) *ᵥ z') z =
      -((Real.sqrt (Tz k r z') * Real.sqrt (Tz k r z) : ℝ) : ℂ) * m (wI k r (Fin.last k)) (wI k r (Fin.last k)) := by
    have e3 := herm_isometry hf.1 (Matrix.of m *ᵥ (g'⁻¹ *ᵥ z'))
      (((Real.sqrt (Tz k r z) : ℝ) : ℂ) • bvec (wI k r (Fin.last k)))
    rw [hf.2.2] at e3
    rw [← mulVec_mulVec, ← mulVec_mulVec, e3, e1, herm_last]
    rfl
  have hTT := mul_pos hT hT'
  rw [e2, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    show Real.sqrt (Tz k r z') * Real.sqrt (Tz k r z) * (Real.sqrt (Tz k r z') * Real.sqrt (Tz k r z)) =
      Tz k r z * Tz k r z' by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hT.le, Real.mul_self_sqrt hT'.le, mul_comm],
    ← mul_sub_one, abs_mul, abs_of_pos hTT, mul_le_mul_iff_right₀ hTT]
  rfl
end GlobalTheory.RankOneExact
