-- Prove2me | solution 1 for GlobalTheory.MeanTop.DividedSlope.g_le_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:28.861981+00:00
-- url     : https://prove2.me/submissions/cad3417d-9d68-4d67-8769-0fa2e48b30a4

import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBarStatement
import Definitions.hex_86.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1BoundStatement
import Definitions.hex_1d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDividedSlopeWeightsBaseHeight
import Theorems.hex_73.hex_07.Thm_GlobalTheory_MeanTop_DividedSlope_T_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField GlobalTheory.MeanTop
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.DividedSlope
variable {ι : Type} [Fintype ι] {N : ℕ} (W : Wts ι N)
omit [Fintype ι]
namespace GlobalTheory.MeanTop.DividedSlope
theorem _root_.solution (hW : W.Hyp) {x : ℤ} (hx : W.h0 ≤ 4 * W.T * x) : W.g ≤ (x : ℝ) := by
  have hT := T_pos W hW
  have hx' : (W.h0 : ℝ) ≤ 4 * W.T * x := by exact_mod_cast hx
  unfold Wts.g
  rw [div_le_iff₀ (by positivity)]
  linarith
end GlobalTheory.MeanTop.DividedSlope
