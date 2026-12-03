-- Prove2me | solution 1 for GlobalTheory.MatchParts.inG_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:51:01.028638+00:00
-- url     : https://prove2.me/submissions/90886cf3-00db-465a-a63c-99a713aa289c

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosedStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_32.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionMatchedPartsDimEq
import Theorems.hex_75.hex_ec.Thm_GlobalTheory_MatchParts_half_div
import Theorems.hex_e6.hex_62.Thm_GlobalTheory_MatchParts_inG_of_half
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_MatchParts_norm_eq
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_T_degenerationData_torsion_structure_algClosed
import Theorems.hex_f9.hex_b2.Thm_GlobalTheory_T_tx_coset_norm_one_and_ne_zero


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
    (hT : N.Tors n g) (hT' : N'.Tors n g') (μ : Match N N' n) (j : ℕ) (p : N.QT (n ^ j)) (p' : N'.QT (n ^ j))
    (h : μ.r _ p p') (hp : N.InG p) : N'.InG p' := by
  have h0 : (n : C) ≠ 0 := fun e => by simp [e] at h1
  refine inG_of_half μ (k' := n ^ (j + 4)) (K := (n ^ (j + 2)) ^ 2) (m := n ^ (j + 2)) (by ring) (by ring)
    (pow_dvd_pow _ (by omega)) (pow_ne_zero _ hn.ne_zero) ⟨_, (pow_mul _ _ _).symm⟩
    (GlobalTheory.T.degenerationData_torsion_structure_algClosed C N n g h0 hT (j + 2)).2.1 ?_ p p' h hp
  exact half_div μ (j + 2) (by omega) (by simpa using (GlobalTheory.T.degenerationData_torsion_structure_algClosed C N n g h0 hT 1).2.1)
    (norm_eq hn ho h1 hI hI' hT hT' μ) (GlobalTheory.T.tx_coset_norm_one_and_ne_zero C N q hI n g hn ho h1 hT (j + 2) (by omega)).2.1
    fun p => ((GlobalTheory.T.tx_coset_norm_one_and_ne_zero C N' q' hI' n g' hn ho h1 hT' (j + 2) (by omega)).1 p).2
end GlobalTheory.MatchParts
