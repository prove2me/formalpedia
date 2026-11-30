-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.l2Norm_nonneg_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:51:05.707123+00:00
-- url     : https://prove2.me/submissions/16b698e7-a425-485e-8db9-cb7638b8464a

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (g : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ l2n g :=
  ENNReal.toReal_nonneg
end GroundTheory.Automorphic.Sobolev
