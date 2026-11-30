-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.measurableSet_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:12:25.075005+00:00
-- url     : https://prove2.me/submissions/2a2a481b-cf75-4d9e-8de0-b23f54605d44

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
variable {k r : ℕ}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (k r : ℕ) : MeasurableSet {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} := by
  have hc : Continuous (fun x : Mt k r => (Matrix.of x)ᴴ * Hpk k r * Matrix.of x) := by
    have hid : Continuous fun x : Mt k r => (x : Matrix _ _ ℂ) := continuous_id
    exact (hid.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hid
  exact (isClosed_eq hc continuous_const).measurableSet
end Formalism.MainNotions.BesselShellMomentBounds
