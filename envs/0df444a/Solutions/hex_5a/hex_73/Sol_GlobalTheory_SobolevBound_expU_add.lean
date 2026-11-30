-- Prove2me | solution 1 for GlobalTheory.SobolevBound.expU_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:33:16.14059+00:00
-- url     : https://prove2.me/submissions/d43c2fbd-acd0-4cc5-a759-f5eb5c51f740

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
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (X : gLie ε) (a b : ℝ) :
    expU ((a + b) • X) = expU (a • X) * expU (b • X) :=
  Subtype.ext (Units.ext (by
    show NormedSpace.exp ((a + b) • (X : Matrix (Fin n) (Fin n) ℂ)) =
      NormedSpace.exp (a • (X : Matrix (Fin n) (Fin n) ℂ)) * NormedSpace.exp (b • (X : Matrix (Fin n) (Fin n) ℂ))
    rw [add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left a).smul_right b)))
end GlobalTheory.SobolevBound
