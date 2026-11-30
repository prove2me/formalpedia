-- Prove2me | solution 1 for GlobalTheory.NilCovSec.continuous_jInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:18:22.256752+00:00
-- url     : https://prove2.me/submissions/d995e25f-8f18-42ce-bc22-c4c1c3c0aff8

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_43.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLieCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCovSec
open GlobalTheory.NilCov
variable {n : ℕ}
variable (ε : Fin n → Bool)
namespace GlobalTheory.NilCovSec
theorem _root_.solution : Continuous (jInv ε) := by
  exact (continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const
end GlobalTheory.NilCovSec
