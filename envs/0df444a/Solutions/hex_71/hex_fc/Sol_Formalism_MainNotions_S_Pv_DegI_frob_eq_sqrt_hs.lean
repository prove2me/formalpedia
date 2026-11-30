-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.DegI.frob_eq_sqrt_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:26.638138+00:00
-- url     : https://prove2.me/submissions/98966244-7c15-4d6a-8d2f-0d8a8d0d599c

import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_48.hex_86.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyDegreeRatioOfL2Uniqueness
import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.S.Pv.DegI
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : frob M = Real.sqrt (Formalism.REAL.hs M) := by
  unfold frob Formalism.REAL.hs
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_norm_sq]
end Formalism.MainNotions.S.Pv.DegI
