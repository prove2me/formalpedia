-- Prove2me | solution 1 for GlobalTheory.SobolevBound.le_beP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:03.517984+00:00
-- url     : https://prove2.me/submissions/e82dc7d4-f496-41a7-9d99-7cc75816454f

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLeStatement
import Definitions.hex_1e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativePropertiesStatement
import Definitions.hex_8f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTranslateLeMultiplicityFundamentalStatement
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingReindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.SobolevBound
namespace GlobalTheory.SobolevBound
theorem _root_.solution {n : ℕ} {b : ℝ} (hn : 8 ≤ n) (hb : (n : ℝ) ^ 19 ≤ b ^ 2) (P : ℕ) : 8 * (n : ℝ) ^ 5 ≤ beP n b P := by
  have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by linarith)
  have h2 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 19 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3 : 8 * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := by
    rw [pow_succ' _ 5]; gcongr
  have h4 : b ^ 2 ≤ Real.sqrt n * b ^ 2 := le_mul_of_one_le_left (sq_nonneg b) h1
  have h5 : 0 ≤ 3 / 2 * ((n : ℝ) * Real.sqrt n) + 3 * (P : ℝ) := by positivity
  unfold beP
  linarith
end GlobalTheory.SobolevBound
