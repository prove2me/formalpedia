-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.exp_mul_pow_le_succ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:34:47.840228+00:00
-- url     : https://prove2.me/submissions/1d8d416d-13f2-4c8d-bc80-94960e17fe35

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.FourierDecayAlt Finset
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k : ℕ) : Real.exp 1 * (k : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 1) ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
    have := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
    have e : -(1 / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
    rwa [e] at this
  have h2 : ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) ≤ Real.exp (-1) := by
    have := pow_le_pow_left₀ (by positivity) h1 (k + 1)
    rw [← Real.exp_nat_mul] at this
    have e : ((k + 1 : ℕ) : ℝ) * -(1 / ((k : ℝ) + 1)) = -1 := by push_cast; field_simp
    rwa [e] at this
  rw [div_pow, div_le_iff₀ (by positivity), Real.exp_neg] at h2
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc Real.exp 1 * (k : ℝ) ^ (k + 1) ≤ Real.exp 1 * ((Real.exp 1)⁻¹ * ((k : ℝ) + 1) ^ (k + 1)) := by gcongr
    _ = ((k : ℝ) + 1) ^ (k + 1) := by field_simp
end Formalism.MainNotions.BridgeLemma
