-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.hint_fubini
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:31:14.676705+00:00
-- url     : https://prove2.me/submissions/908dbf27-d637-41f3-910c-1fa0322b5b14

import Mathlib
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Definitions.hex_9d.hex_2b.Def_ReciprocityTheory_SemistableReduction_RestBlockSubstIsMultiHomogeneous
import Definitions.hex_16.hex_e0.Def_ReciprocityTheory_SemistableReduction_IntCoresA
import Definitions.hex_e7.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HintIntOfBounds
import Theorems.hex_8a.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_mpSplit
import Theorems.hex_0b.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_blockPoint_eq
import Theorems.hex_fe.hex_91.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_sphereLogIntegrable
import Theorems.hex_3f.hex_a8.Thm_ReciprocityTheory_MultiplicativeHeights_blockSphereMeasure_isProbability
import Theorems.hex_8d.hex_6d.Thm_ReciprocityTheory_MultiplicativeHeights_sphereMeasure_isProbability


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open MeasureTheory ReciprocityTheory.MultiplicativeHeights
namespace ReciprocityTheory.ChartRestriction.G.T0
theorem _root_.solution {D n : ℕ} (hn : 0 < n) {a : Fin (D + 1) → ℕ}
    {F : MvPolynomial (Fin (D + 1) × Fin n) ℂ} (hF0 : F ≠ 0) (hF : IsMultiHomogeneous a F) :
    Integrable (fun z : BlockSphere D n =>
      ∫ s, Real.log ‖MvPolynomial.eval (hintPt (spherePoint s) z) F‖ ∂(sphereProb n))
      (blockSphereProb D n) := by
  haveI := sphereMeasure_isProbability hn
  haveI := blockSphereMeasure_isProbability (B := D) hn
  set G : UnitSphereC n × BlockSphere D n → ℝ :=
    fun p => Real.log ‖MvPolynomial.eval (hintPt (spherePoint p.1) p.2) F‖ with hG
  have hint : Integrable G ((sphereProb n).prod (blockSphereProb D n)) := by
    rw [← (hint_mpSplit D n hn).integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => UnitSphereC n) 0).measurableEmbedding]
    refine (ReciprocityTheory.MultiplicativeHeights.Closed.sphereLogIntegrable (D + 1) n a F hF0 hF).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, hG]
    rw [hint_blockPoint_eq]
    rfl
  exact hint.integral_prod_right
end ReciprocityTheory.ChartRestriction.G.T0
