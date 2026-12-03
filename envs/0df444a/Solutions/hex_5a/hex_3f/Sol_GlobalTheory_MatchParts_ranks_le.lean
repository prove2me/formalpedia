-- Prove2me | solution 1 for GlobalTheory.MatchParts.ranks_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:56:02.987849+00:00
-- url     : https://prove2.me/submissions/5e2a9bd4-8ab9-4546-aa48-9417f4740ebc

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosedStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_32.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionMatchedPartsDimEq
import Theorems.hex_20.hex_0f.Thm_GlobalTheory_MatchParts_rank_le
import Theorems.hex_06.hex_10.Thm_GlobalTheory_MatchParts_tors_le
import Theorems.hex_52.hex_3a.Thm_GlobalTheory_MatchParts_inG_imp
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_T_degenerationData_torsion_structure_algClosed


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
    (hT : N.Tors n g) (hT' : N'.Tors n g') (μ : Match N N' n) :
    Module.finrank ℤ N.X ≤ Module.finrank ℤ N'.X ∧
      2 * g + Module.finrank ℤ N.X ≤ 2 * g' + Module.finrank ℤ N'.X := by
  have h0 : (n : C) ≠ 0 := fun e => by simp [e] at h1
  exact ⟨rank_le μ hn.one_lt rfl (fun p p' h => inG_imp hn ho h1 hI' hI hT' hT (flip μ) 1 p' p h)
      (GlobalTheory.T.degenerationData_torsion_structure_algClosed C N n g h0 hT 1).2.2.1,
    tors_le μ hn.one_lt rfl (inG_imp hn ho h1 hI hI' hT hT' μ 1)
      (GlobalTheory.T.degenerationData_torsion_structure_algClosed C N n g h0 hT 1).2.2.2.1 (GlobalTheory.T.degenerationData_torsion_structure_algClosed C N' n g' h0 hT' 1).2.2.2.1⟩
end GlobalTheory.MatchParts
