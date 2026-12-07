-- Prove2me | solution 2 for GroundTheory.PAdicHodge.AnnulusRing.coeff_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:57.831484+00:00
-- url     : https://prove2.me/submissions/fcb947a0-bf68-468e-9724-3640442fb5d6

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ}
theorem solution (f g : AnnulusRing K I) : (f * g).coeff = cmul f.coeff g.coeff := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
