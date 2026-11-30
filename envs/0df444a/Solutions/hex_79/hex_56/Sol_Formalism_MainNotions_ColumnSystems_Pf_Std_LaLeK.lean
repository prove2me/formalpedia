-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.LaLeK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:32.496127+00:00
-- url     : https://prove2.me/submissions/e9f291ac-48ac-4412-8c8d-75b94de0e5ad

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
open Formalism.MainNotions.ColumnSystems.Pf.Std
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf.Std
theorem _root_.solution (S : Std C0 Cde CE1 CE2 H X) : X.La C0 ≤ X.k := by
  have hL := S.LaN
  have hN := S.N2
  have hLa := S.La1
  have h : 2 * X.La C0 ≤ X.N * X.La C0 := mul_le_mul_of_nonneg_right hN (by linarith)
  nlinarith
end Formalism.MainNotions.ColumnSystems.Pf.Std
