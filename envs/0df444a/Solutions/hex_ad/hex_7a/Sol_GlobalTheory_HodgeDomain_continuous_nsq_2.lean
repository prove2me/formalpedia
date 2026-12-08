-- Prove2me | solution 2 for GlobalTheory.HodgeDomain.continuous_nsq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:33.619838+00:00
-- url     : https://prove2.me/submissions/8a8242f7-430e-40e5-9cec-a849c66d97ae

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι n : Type} [Fintype ι] [Fintype n]
theorem solution (M : ι → Matrix n n ℂ) : Continuous (nsq M) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold nsq; first | fun_prop | continuity | measurability | simp_all | aesop)
