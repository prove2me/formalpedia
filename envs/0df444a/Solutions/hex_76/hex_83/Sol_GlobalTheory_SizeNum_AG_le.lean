-- Prove2me | solution 1 for GlobalTheory.SizeNum.AG_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:17:06.141861+00:00
-- url     : https://prove2.me/submissions/d9e6dfcf-4694-4c18-a0f8-e4849d9c7b5f

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHyps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SizeNum
namespace GlobalTheory.SizeNum
theorem _root_.solution (k r : ℕ) (n : ℝ) (hn : n = 2 * r + k + 1) :
    0 ≤ Formalism.FourierDecayAlt.ThreeDimData.AG k r ∧ Formalism.FourierDecayAlt.ThreeDimData.AG k r ≤ 4 * n ^ 2 := by
  subst hn
  unfold Formalism.FourierDecayAlt.ThreeDimData.AG
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor
  · positivity
  · nlinarith [mul_le_mul (show (k : ℝ) + r ≤ 2 * r + k + 1 by linarith)
      (show (r : ℝ) + 1 ≤ 2 * r + k + 1 by linarith) (by positivity) (by positivity)]
end GlobalTheory.SizeNum
