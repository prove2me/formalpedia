-- Prove2me | solution 1 for GlobalTheory.ThetaRank.Model.seriesLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:20.307141+00:00
-- url     : https://prove2.me/submissions/defa36b8-442e-441b-89c1-e6c2f7d64db3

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
theorem _root_.solution : cls.SeriesLaw := fun _ _ _ P => (one_smul ℤ ((2 : ℤ) • (show Fin 2 → ℚ from P))).symm
end GlobalTheory.ThetaRank.Model
