-- Prove2me | solution 1 for GlobalTheory.T.etC_a2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:58:13.233061+00:00
-- url     : https://prove2.me/submissions/c825bfa0-799f-484d-bd6e-c02822ccfe2b

import Mathlib
import Definitions.hex_a6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomology
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomologyStatement
import Theorems.hex_f2.hex_ce.Thm_GlobalTheory_EtC_smooth_surjective_cech_descent_cohomology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.EtC.A2 := by
  first | exact @GlobalTheory.EtC.smooth_surjective_cech_descent_cohomology | exact GlobalTheory.EtC.smooth_surjective_cech_descent_cohomology | (intros; apply GlobalTheory.EtC.smooth_surjective_cech_descent_cohomology <;> assumption)
end _root_.GlobalTheory.T
