-- Prove2me | solution 2 for GlobalTheory.SeqCx.DblBd.single_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:40:29.836962+00:00
-- url     : https://prove2.me/submissions/9f6d8d8a-ff5d-4a2a-89d7-92671ecc94c3

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_13.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
import Definitions.hex_31.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqDoubleComplexBoundaryRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.DblBd
theorem solution {α : Type} (a : α) (r : ℤ) :
    Finsupp.single a r = r • Finsupp.single a (1 : ℤ) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
