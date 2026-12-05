-- Prove2me | solution 1 for GlobalTheory.PairLift.FromSigned.cube_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:50:20.0765+00:00
-- url     : https://prove2.me/submissions/ec1124b5-7d7e-4e50-bf97-9ddf32e19708

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_36.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.FromSigned
namespace GlobalTheory.PairLift.FromSigned
theorem _root_.solution {n t N : ℕ} (h : n + t ≤ N) : (((n + t : ℕ) : ℝ)) ^ 3 ≤ 2 * (N : ℝ) ^ 3 := by
  have h1 : ((n + t : ℕ) : ℝ) ≤ N := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((n + t : ℕ) : ℝ) := by positivity
  have := pow_le_pow_left₀ h0 h1 3
  have : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  linarith
end GlobalTheory.PairLift.FromSigned
