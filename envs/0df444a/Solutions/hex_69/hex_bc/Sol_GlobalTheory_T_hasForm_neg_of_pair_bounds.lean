-- Prove2me | solution 1 for GlobalTheory.T.hasForm_neg_of_pair_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:24:48.159321+00:00
-- url     : https://prove2.me/submissions/d059984e-ada8-489b-b5b9-66cfbca2e765

import Mathlib
import Definitions.hex_d4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBounds
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_6b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBoundsStatement
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_RealLift_hasForm_neg_of_formEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.RealLift.FormEx → ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), P ≤ S → Q ≤ R → 0 < k → 0 < k' → x - Formalism.BasicNotions.TH.cPair S R = k → x + Formalism.BasicNotions.TH.cPair S R = k' → GlobalTheory.RealLift.HasForm P Q R S (-x) := by
  first | exact @GlobalTheory.RealLift.hasForm_neg_of_formEx | exact GlobalTheory.RealLift.hasForm_neg_of_formEx | (intros; apply GlobalTheory.RealLift.hasForm_neg_of_formEx <;> assumption)
