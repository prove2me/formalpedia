-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nf_arith_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:35:09.985381+00:00
-- url     : https://prove2.me/submissions/94279c93-85b8-4164-90b7-66e517eebea3

import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (C₁ R x N : ℝ) (hC₁ : 0 ≤ C₁) (hR1 : 1 ≤ R) (hx1 : 1 ≤ x) (hN0 : 0 ≤ N) :
    C₁ * R * x * (N + 1) ≤ C₁ * (R ^ 4 * (N * x ^ 2 + x ^ 3)) := by
  have h4 : R ≤ R ^ 4 := le_self_pow₀ hR1 (by norm_num)
  have h2 : x ≤ x ^ 2 := le_self_pow₀ hx1 (by norm_num)
  have h3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have hS : x * (N + 1) ≤ N * x ^ 2 + x ^ 3 := by nlinarith
  have hx0 : 0 ≤ x * (N + 1) := mul_nonneg (by linarith) (by linarith)
  have hR0 : 0 ≤ R ^ 4 := by positivity
  have hmain : R * (x * (N + 1)) ≤ R ^ 4 * (N * x ^ 2 + x ^ 3) := mul_le_mul h4 hS hx0 hR0
  calc C₁ * R * x * (N + 1) = C₁ * (R * (x * (N + 1))) := by ring
    _ ≤ C₁ * (R ^ 4 * (N * x ^ 2 + x ^ 3)) := mul_le_mul_of_nonneg_left hmain hC₁
end Formalism.FourierDecayAlt.P.CutBP
