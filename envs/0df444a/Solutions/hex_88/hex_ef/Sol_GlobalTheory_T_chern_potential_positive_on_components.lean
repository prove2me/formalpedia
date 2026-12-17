-- Prove2me | solution 1 for GlobalTheory.T.chern_potential_positive_on_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:52:06.258145+00:00
-- url     : https://prove2.me/submissions/f884a33c-5a80-4fd3-b53b-958ed68678db

import Mathlib
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_07.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponentsStatement
import Theorems.hex_b7.hex_c2.Thm_GlobalTheory_AmplePos_ample_isPosPot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y), O.Reads A T H → ∀ (c : O.s.Comp) (σ : Fin ((T.M c).n + 1)), ReciprocityTheory.AnForm.M.IsPosPot ((T.M c).A σ) ((T.F c).a σ) := by
  first | exact @GlobalTheory.AmplePos.ample_isPosPot | exact GlobalTheory.AmplePos.ample_isPosPot | (intros; apply GlobalTheory.AmplePos.ample_isPosPot <;> assumption)
end _root_.GlobalTheory.T
