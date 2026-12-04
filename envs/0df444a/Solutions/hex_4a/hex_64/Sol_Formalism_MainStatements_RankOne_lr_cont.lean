-- Prove2me | solution 1 for Formalism.MainStatements.RankOne.lr_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:09:43.237012+00:00
-- url     : https://prove2.me/submissions/3f8e151f-f3b7-41df-9fb5-2b062431340c

import Definitions.hex_5b.hex_7d.Def_CompanionTheory_AutomorphicTheory_RankOneTori_RpowNegLe
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Definitions.hex_ff.hex_bc.Def_CompanionTheory_AutomorphicTheory_RankOneTori_MatGroupOf
import Theorems.hex_91.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_of
import Theorems.hex_cd.hex_d7.Thm_PI_WUN_continuous_of
import Theorems.hex_16.hex_25.Thm_PI_continuous_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}
namespace Formalism.MainStatements.RankOne
theorem _root_.solution (a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Continuous (lr (k := k) (r := r) a b) := by
  show Continuous fun x : Mt k r => (a * (Matrix.of x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) * b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
  exact (continuous_const.matrix_mul PI.WUN.continuous_of).matrix_mul continuous_const
end Formalism.MainStatements.RankOne
