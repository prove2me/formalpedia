-- Prove2me | solution 1 for GlobalTheory.CellMaj.meas_pairMaj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:30:29.405131+00:00
-- url     : https://prove2.me/submissions/1dd7bb76-958b-4d6f-9feb-42d06caee231

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellConv
import Theorems.hex_f5.hex_41.Thm_GlobalTheory_CellMaj_meas_inv
import Theorems.hex_57.hex_64.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_gN_meas
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_6b.hex_f1.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_gN_meas
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellMaj
open Formalism.FourierDecayAlt
namespace GlobalTheory.CellMaj
theorem _root_.solution {k r : ℕ} (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (b : ℝ) :
    Measurable (pairMaj (k := k) (r := r) γ b) := by
  have hc : Continuous fun q : (Mt k r × Mt k r) × (Mt k r × Mt k r) =>
      (Matrix.of.symm ((Matrix.of q.1.1 : B.Mat k r) * Matrix.of q.1.2 * γ * Matrix.of q.2.2 * Matrix.of q.2.1) : Mt k r) := by
    have a1 : Continuous fun q : (Mt k r × Mt k r) × (Mt k r × Mt k r) => (Matrix.of q.1.1 : B.Mat k r) := continuous_fst.fst
    have a2 : Continuous fun q : (Mt k r × Mt k r) × (Mt k r × Mt k r) => (Matrix.of q.1.2 : B.Mat k r) := continuous_fst.snd
    have a3 : Continuous fun q : (Mt k r × Mt k r) × (Mt k r × Mt k r) => (Matrix.of q.2.1 : B.Mat k r) := continuous_snd.fst
    have a4 : Continuous fun q : (Mt k r × Mt k r) × (Mt k r × Mt k r) => (Matrix.of q.2.2 : B.Mat k r) := continuous_snd.snd
    exact (((a1.matrix_mul a2).matrix_mul continuous_const).matrix_mul a4).matrix_mul a3
  have hm : Measurable fun p : PairSp k r =>
      (((Matrix.of.symm ((Matrix.of p.1.1 : B.Mat k r)⁻¹) : Mt k r), (Matrix.of.symm ((Matrix.of p.1.2 : B.Mat k r)⁻¹) : Mt k r)),
        (p.2.1, p.2.2)) :=
    (((meas_inv k r).comp measurable_fst.fst).prodMk ((meas_inv k r).comp measurable_fst.snd)).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd)
  have h := hc.measurable.comp hm
  exact ((P.HaarUniquenessConjugation.gN_meas k r).comp h).pow_const _
end GlobalTheory.CellMaj
