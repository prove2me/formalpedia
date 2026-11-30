-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sza_cast_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:41:29.40933+00:00
-- url     : https://prove2.me/submissions/d034813a-ae94-4fa1-a4cf-5cea7c4b13b1

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_76.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MassRatioFormula
import Definitions.hex_1d.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryAOfPropositionA
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Theorems.hex_90.hex_aa.Thm_Formalism_MainNotions_BridgeLemma_sza_m_eq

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) :
    (((D.R.m - 1) * D.R.k + D.R.m * (D.R.m - 1) / 2 : ℕ) : ℝ) =
      ((D.R.m : ℝ) - 1) * D.R.k + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2 ∧
    ((D.R.k * D.R.m + D.R.m * (D.R.m - 1) / 2 : ℕ) : ℝ) =
      (D.R.k : ℝ) * D.R.m + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2 := by
  have hm := sza_m_eq D
  have hm1 : 1 ≤ D.R.m := by omega
  have hdiv : 2 ∣ D.R.m * (D.R.m - 1) := by
    refine ⟨(D.R.rS + 1) * (2 * D.R.rS + 1), ?_⟩
    rw [← hm, show 2 * D.R.rS + 2 - 1 = 2 * D.R.rS + 1 by omega]
    ring
  have hc : ((D.R.m * (D.R.m - 1) / 2 : ℕ) : ℝ) = (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2 := by
    rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one, Nat.cast_ofNat]
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one, hc]
  · rw [Nat.cast_add, Nat.cast_mul, hc]
end Formalism.MainNotions.BridgeLemma
