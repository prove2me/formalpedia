-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.norm_l_pos
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T22:28:06.284427+00:00
-- url     : https://prove2.me/submissions/9f6f5b51-f6ef-4b4e-8866-9980b1132712

import Definitions.hex_f7.hex_c1.Def_Formalism_GaussJetBounds_StatementV
import Definitions.hex_39.hex_87.Def_Formalism_GaussJetBounds_GaussJetProofs_CoefficientBoundMembership
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_08.hex_66.Def_Formalism_GaussJetBounds_GaussJetProofs_TheoremAMatrixEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
namespace Formalism.DworkPowerSeriesWeights
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] : 0 < ‖(l : ℂ_[l])‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 hl.out.ne_zero)
end Formalism.DworkPowerSeriesWeights
