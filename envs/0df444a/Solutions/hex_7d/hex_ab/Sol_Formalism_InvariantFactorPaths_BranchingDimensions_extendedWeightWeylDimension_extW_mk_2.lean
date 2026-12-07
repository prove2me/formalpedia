-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.BranchingDimensions.extendedWeightWeylDimension.extW_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:50:54.49304+00:00
-- url     : https://prove2.me/submissions/659fe419-1506-435e-93b5-32dee612aa5b

import Definitions.hex_2f.hex_c2.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_StatementT
import Definitions.hex_af.hex_12.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_TTotal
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
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.BranchingDimensions
open Letters
open Formalism.InvariantFactorPaths.BranchingDimensions.extendedWeightWeylDimension
theorem solution {n : ℕ} (f : ℕ → ℤ) (m : ℕ) :
    extW (fun l : Fin n => f l.val) m = if m < n then f m else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
