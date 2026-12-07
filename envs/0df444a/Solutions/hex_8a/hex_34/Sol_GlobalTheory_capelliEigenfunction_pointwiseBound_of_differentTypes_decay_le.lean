-- Prove2me | solution 1 for GlobalTheory.capelliEigenfunction_pointwiseBound_of_differentTypes.decay_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:25.676507+00:00
-- url     : https://prove2.me/submissions/74f3cb9c-30bb-456c-86e8-b33090fca61c

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WithRightAction
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerMapsThreePlacesExists
import Definitions.hex_4c.hex_0b.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_AmapsShExists
import Definitions.hex_2f.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GridsAtPlaceLongCutNormaliserPositiveStatement
import Definitions.hex_09.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionBoundThreePlacesStatement
import Definitions.hex_aa.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionPointwiseBoundOfDifferentTyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.capelliEigenfunction_pointwiseBound_of_differentTypes
namespace GlobalTheory.capelliEigenfunction_pointwiseBound_of_differentTypes
theorem _root_.solution (c₃ Cc r n N A e : ℝ) (hc : c₃ ≤ Cc) (h0 : 0 ≤ Cc) (hr : 0 ≤ r) (hn : r + 1 ≤ n) (hN : 0 ≤ N)
    (he : 0 ≤ e) (h : Cc * (r + 1) ^ 4 * (N * n ^ 2 + n ^ 3) ≤ A - e) :
    c₃ * (r + 1) ^ 2 * (r * n + 1) ≤ A := by
  have h1 : (1 : ℝ) ≤ r + 1 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have h2 : (r + 1) ^ 2 ≤ (r + 1) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have h3 : r * n + 1 ≤ N * n ^ 2 + n ^ 3 := by
    have a1 : r * n + 1 ≤ n ^ 2 := by nlinarith
    have a2 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
    have a3 : 0 ≤ N * n ^ 2 := by positivity
    linarith
  have h4 : 0 ≤ r * n + 1 := by positivity
  calc c₃ * (r + 1) ^ 2 * (r * n + 1) ≤ Cc * (r + 1) ^ 2 * (r * n + 1) := by gcongr
    _ ≤ Cc * (r + 1) ^ 4 * (N * n ^ 2 + n ^ 3) := by gcongr
    _ ≤ A := by linarith
end GlobalTheory.capelliEigenfunction_pointwiseBound_of_differentTypes
