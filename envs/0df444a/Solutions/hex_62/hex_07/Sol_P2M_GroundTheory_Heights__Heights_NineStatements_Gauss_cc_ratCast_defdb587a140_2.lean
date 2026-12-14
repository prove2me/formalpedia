-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_NineStatements_Gauss_cc_ratCast_defdb587a140
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:55:40.657176+00:00
-- url     : https://prove2.me/submissions/5b3da128-fb47-4909-a7fe-eaba8db26d23

import Mathlib
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_83.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GaussCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements GroundTheory.Heights₂.Heights.NineStatements.Gauss
open NumberField Polynomial
open scoped Matrix ComplexConjugate
theorem solution (q : ℚ) : cc (q : Em) = q := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
