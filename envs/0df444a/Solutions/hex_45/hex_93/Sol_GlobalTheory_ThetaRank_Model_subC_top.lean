-- Prove2me | solution 1 for GlobalTheory.ThetaRank.Model.subC_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:32:09.191746+00:00
-- url     : https://prove2.me/submissions/c861dba1-385c-4819-9b39-fcbabfd523ad

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open GlobalTheory.ThetaRank.Model
namespace GlobalTheory.ThetaRank.Model
theorem _root_.solution : cx.subC ⊤ = ⊤ := by
  show ((⊤ : Submodule ℤ (Fin 2 → ℚ)).baseChange ℂ).map c2.toLinearMap = ⊤
  rw [Submodule.baseChange_top, Submodule.map_top, LinearEquiv.range]
end GlobalTheory.ThetaRank.Model
