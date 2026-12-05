-- Prove2me | solution 1 for GlobalTheory.T.cosetIndicatorThetaRefinement_proof
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:17:06.013767+00:00
-- url     : https://prove2.me/submissions/6ae5d61e-b4ed-443c-9373-f994c9529621

import Mathlib
import Definitions.hex_a0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaRefinementProof
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_89.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaRefinementProofStatement
import Theorems.hex_24.hex_6c.Thm_GlobalTheory_ColNorms_coset_refinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.ColNorms.CosetRefinement := by
  first | exact @GlobalTheory.ColNorms.coset_refinement | exact GlobalTheory.ColNorms.coset_refinement | (intros; apply GlobalTheory.ColNorms.coset_refinement <;> assumption)
