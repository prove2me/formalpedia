-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.bessel_shell_statement_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:05:37.408073+00:00
-- url     : https://prove2.me/submissions/40bcac5d-493b-4fe4-9110-0a9212be058d

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_56.hex_4a.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_second_bound_64
import Theorems.hex_4d.hex_d0.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_first_assertions
import Theorems.hex_27.hex_a0.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_first_bound_one_place
import Theorems.hex_44.hex_a6.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_weighted_bound_one_place
import Theorems.hex_55.hex_e9.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_uniform_bound_one_place
import Theorems.hex_c8.hex_a9.Thm_Formalism_MainNotions_BesselShellMomentBounds_expansion_of_all_cell_expansion
import Theorems.hex_4d.hex_5f.Thm_Formalism_MainNotions_BesselShellMomentBounds_conjugate_expansion_near_param
import Theorems.hex_51.hex_ae.Thm_Formalism_MainNotions_BesselShellMomentBounds_expansion_norm_bound_of_expansion
import Theorems.hex_b8.hex_c6.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_bounds_of_one_steps
import Theorems.hex_a7.hex_f3.Thm_Formalism_MainNotions_OnePlaceEstimates_bessel_expansion_of_near


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Aw Cu Cg Cq Cg' C1 CardSubmodulesOfIndexLePow C2 Cs Cb Cgf Cf : ℝ) (A : ℕ) (hCg : 2 ≤ Cg) (hCs : 0 ≤ Cs)
    (hC1 : 1 ≤ C1) (twice_smooth_le_first : 2 * Cs ≤ C1) (constant_log_relation : 0 ≤ CardSubmodulesOfIndexLePow) (hC2 : CardSubmodulesOfIndexLePow + (Real.logb 2 C1 + 4 + |Ch|) ≤ C2)
    (h : BesselShellOpenHypotheses D Ch Aw Cu Cg Cq Cg' C1 CardSubmodulesOfIndexLePow Cs Cb Cgf Cf A) : aux₃ D Ch Aw Cu Cg Cq Cg' C1 C2 Cb 64 Cgf Cf := by
  have hCg1 : 1 ≤ Cg := by linarith
  have e : Cb - 6 + 6 = Cb := by ring
  have h92x := bessel_expansion_of_near h.conjugateExpansionNearLambda
  have h92e := expansion_of_all_cell_expansion D Ch Cg Cq Cb h92x
  refine ⟨h.bp, ?_, theorem_B_second_bound_64 D, ?_, h.p90, h.p91,
    expansion_norm_bound_of_expansion D Ch Cg Cq Cb hCg1 h.jMeas h.exFam h92e, h92e, h.ubp, ?_,
    shell_bounds_of_one_steps D Ch Cg Cq Cs C1 CardSubmodulesOfIndexLePow C2 hCg1 hCs hC1 twice_smooth_le_first constant_log_relation hC2 h.shell h.phMeas h.lowK h.shellMomentStep h.shellEnergyOneStep,
    theorem_B_first_assertions D, h.fr, h92x, h.p90d, h.p90P, h.p92c, conjugate_expansion_near_param D Ch Cg Cq Cb h.conjugateExpansionNearLambda, h.conjugateExpansionNearLambda⟩
  · have := theorem_B_first_bound_one_place hCg h.one1
    rwa [e] at this
  · have := theorem_B_weighted_bound_one_place hCg h.one3
    rwa [e] at this
  · have := theorem_B_uniform_bound_one_place hCg h.oneUnitaryFirstPlace h.oneUnitaryThirdPlace
    rwa [e] at this
end Formalism.MainNotions.BesselShellMomentBounds
