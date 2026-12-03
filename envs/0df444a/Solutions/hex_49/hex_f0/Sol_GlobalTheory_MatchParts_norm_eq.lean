-- Prove2me | solution 1 for GlobalTheory.MatchParts.norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:45:36.518497+00:00
-- url     : https://prove2.me/submissions/f2b1336c-b95e-4f6b-90da-6b5a3a4ab6fa

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosedStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_32.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionMatchedPartsDimEq
import Theorems.hex_53.hex_1b.Thm_GlobalTheory_MatchParts_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
open GlobalTheory GlobalTheory.MatchParts
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  {N N' : NumD C} {q : QuadraticMap ℤ N.X ℝ} {q' : QuadraticMap ℤ N'.X ℝ} {n g g' : ℕ}
namespace GlobalTheory.MatchParts
theorem _root_.solution (hn : n.Prime) (ho : Odd n) (h1 : ‖(n : C)‖ = 1) (hI : N.Int q) (hI' : N'.Int q')
    (hT : N.Tors n g) (hT' : N'.Tors n g') (μ : Match N N' n) : ‖μ.c₀‖ = 1 := by
  refine le_antisymm (norm_le hn ho h1 hI hI' hT hT' μ) ?_
  have : ‖μ.c₀⁻¹‖ ≤ 1 := norm_le hn ho h1 hI' hI hT' hT (flip μ)
  rwa [norm_inv, inv_le_one₀ (norm_pos_iff.2 μ.c₀_ne)] at this
end GlobalTheory.MatchParts
