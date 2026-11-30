-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_bounds_of_one_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:43.20819+00:00
-- url     : https://prove2.me/submissions/8dd7e5b7-fcad-4427-843d-45761df23e67

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_0d.hex_cb.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_bounds_of_moment_energy
import Theorems.hex_81.hex_af.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_energy_bound_of_one_step
import Theorems.hex_ec.hex_6f.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_moment_bound_of_one_step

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
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq Cs C1 CardSubmodulesOfIndexLePow C2 : ℝ) (hCg : 1 ≤ Cg) (hCs : 0 ≤ Cs) (hC1 : 1 ≤ C1)
    (twice_smooth_le_first : 2 * Cs ≤ C1) (constant_log_relation : 0 ≤ CardSubmodulesOfIndexLePow) (hC2 : CardSubmodulesOfIndexLePow + (Real.logb 2 C1 + 4 + |Ch|) ≤ C2) (hSm : ShellSmooth D)
    (hMe : PhMeas D) (hLow : LowestKTypeRightInvariant D Ch Cg) (hsa : ShellMomentOneStep D Ch Cg Cq C1 CardSubmodulesOfIndexLePow) (hsb : ShellEnergyOneStep D Ch Cg Cq Cs) :
    SubmultiplicativeLocalNorm D Ch Cg Cq C1 C2 := by
  exact shell_bounds_of_moment_energy D Ch Cg Cq C1 CardSubmodulesOfIndexLePow C2 hCg hC1 constant_log_relation hC2 hSm hMe hLow
    (shell_moment_bound_of_one_step D Ch Cg Cq C1 CardSubmodulesOfIndexLePow hSm hsa) (shell_energy_bound_of_one_step D Ch Cg Cq Cs C1 hCg hCs twice_smooth_le_first hSm hMe hsb)
end Formalism.MainNotions.BesselShellMomentBounds
