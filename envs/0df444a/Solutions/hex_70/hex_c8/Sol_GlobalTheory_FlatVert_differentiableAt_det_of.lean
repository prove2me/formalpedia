-- Prove2me | solution 1 for GlobalTheory.FlatVert.differentiableAt_det_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:55:19.183206+00:00
-- url     : https://prove2.me/submissions/adec01ec-66da-41d4-89f4-a55ef8964038

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_FlatVert_differentiableAt_finset_prod_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.FlatVert
namespace GlobalTheory.FlatVert
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : F → Matrix n n ℝ} {x : F}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  exact (differentiableAt_finset_prod_of Finset.univ (f := fun i y => M y (σ i) i)
    fun i _ => h _ _).const_mul _
end GlobalTheory.FlatVert
