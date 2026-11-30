-- Prove2me | solution 1 for GlobalTheory.Mean4O.size_positive_heights_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:12:38.107265+00:00
-- url     : https://prove2.me/submissions/7f90d3a0-530b-4594-a800-dc5e90648281

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
import Definitions.hex_53.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightsOfParts
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizePositiveHeightsOfTie
import Theorems.hex_55.hex_65.Thm_GlobalTheory_Mean4O_polySize_of_tie
import Theorems.hex_a6.hex_5f.Thm_GlobalTheory_Mean4O_positive_of_tie
import Theorems.hex_70.hex_3e.Thm_GlobalTheory_Mean4O_heights_of_tie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution : (∀ (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y) (A : SlopeTestRemainingChoices Y) (Φ : ℝ → Fn Y), TieDeg T → TiePs T A → LimFam Φ → VertBd T → PolySize A Φ) ∧ (∀ (D : D7) (V : DivX D) (P : DIV.Align.PrinLev V) (S : HS D) (κ : V.Lev), HidaSetting D V S κ → DIV.Align.LevB P κ → ∀ (T : Real0 (V.shv S κ)) (A : SlopeTestRemainingChoices (V.shv S κ)), NefHodgeTateLattices V P → Conclusion2 V P → (∀ c, (T.F c).FamS) → TieM T A → NefGlue A → Positive A) ∧ (∀ (D : D7) (Y : ShimX D.what₂.Tau) (A : SlopeTestRemainingChoices Y) (H : Ht Y), HtCmp A H → HtInt H → HtBd H → HtUp A H → Heights A) :=
  ⟨polySize_of_tie, positive_of_tie, heights_of_tie⟩
end GlobalTheory.Mean4O
