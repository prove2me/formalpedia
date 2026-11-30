-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_bounds_uniform_in_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:05:52.53104+00:00
-- url     : https://prove2.me/submissions/4d106b90-8cb0-46ed-8cd2-0b23e8b0901a

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_48.hex_dc.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_bounds_of_four_clauses
import Theorems.hex_b2.hex_43.Thm_Formalism_MainNotions_BesselShellMomentBounds_majorant_ge_lowest_coordinate_sq
import Theorems.hex_e3.hex_e5.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_tail_bound_of_moment_energy
import Theorems.hex_2a.hex_a3.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_moment_bound_mono_const
import Theorems.hex_ea.hex_61.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_moment_bound_anti_const
import Theorems.hex_5a.hex_57.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_tail_bound_anti_const
import Theorems.hex_57.hex_da.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_energy_bound_mono_const
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (D : D7) (Ch Cg Cq C1₀ CardSubmodulesOfIndexLePow C2 : ℝ) (hCg : 1 ≤ Cg) (hC1 : 1 ≤ C1₀) (constant_log_relation : 0 ≤ CardSubmodulesOfIndexLePow)
    (hC2 : CardSubmodulesOfIndexLePow + (Real.logb 2 C1₀ + 4 + |Ch|) ≤ C2) (hSm : ShellSmooth D) (hMe : PhMeas D) (hLow : LowestKTypeRightInvariant D Ch Cg)
    (ha : ShellMomentBound D Ch Cg Cq C1₀ CardSubmodulesOfIndexLePow) (hb : ShellEnergyBound D Ch Cg Cq C1₀) : ∀ C1 ≥ C1₀, SubmultiplicativeLocalNorm D Ch Cg Cq C1 C2 := by
  intro C1 hC1ge
  have hlog : 0 ≤ Real.logb 2 C1₀ := Real.logb_nonneg one_lt_two hC1
  have hC2' : CardSubmodulesOfIndexLePow ≤ C2 := by have := abs_nonneg Ch; linarith
  have h0 : 0 < C1₀ := by linarith
  exact shell_bounds_of_four_clauses D Ch Cg Cq C1 C2 hLow
    (shell_moment_bound_anti_const D Ch Cg Cq C1₀ C1 C2 hCg h0 hC1ge (shell_moment_bound_mono_const D Ch Cg Cq C1₀ CardSubmodulesOfIndexLePow C2 hCg hC2' ha))
    (shell_energy_bound_mono_const D Ch Cg Cq C1₀ C1 hCg h0.le hC1ge hb) (majorant_ge_lowest_coordinate_sq D)
    (shell_tail_bound_anti_const D Ch Cg Cq C1₀ C1 C2 hCg h0 hC1ge
      (shell_tail_bound_of_moment_energy D Ch Cg Cq C1₀ CardSubmodulesOfIndexLePow C2 hCg hC1 constant_log_relation hC2 hSm hMe ha hb))
end Formalism.MainNotions.BesselShellMomentBounds
