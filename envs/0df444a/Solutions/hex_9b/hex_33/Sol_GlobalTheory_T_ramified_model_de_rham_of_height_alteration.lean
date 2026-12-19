-- Prove2me | solution 1 for GlobalTheory.T.ramified_model_de_rham_of_height_alteration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:05:30.489207+00:00
-- url     : https://prove2.me/submissions/7be31703-6271-4e84-90fa-2d5a61046bea

import Mathlib
import Definitions.hex_a0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedModelDeRhamOfHeightAlteration
import Definitions.hex_8d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelDR
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedModelDeRhamOfHeightAlterationStatement
import Theorems.hex_3d.hex_b2.Thm_GlobalTheory_TwoLat_ramModelDR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.CovTestDR GlobalTheory.EigWhole
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.RegularAlteration → GlobalTheory.EigWholeDR.RamModelDR := by
  first | exact @GlobalTheory.TwoLat.ramModelDR | exact GlobalTheory.TwoLat.ramModelDR | (intros; apply GlobalTheory.TwoLat.ramModelDR <;> assumption)
end _root_.GlobalTheory.T
