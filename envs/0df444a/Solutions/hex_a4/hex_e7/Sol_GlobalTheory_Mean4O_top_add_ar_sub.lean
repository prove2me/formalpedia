-- Prove2me | solution 1 for GlobalTheory.Mean4O.top_add_ar_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:08.385663+00:00
-- url     : https://prove2.me/submissions/6027b7f1-eccf-4ec2-96e6-a5b952d361a4

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
import Theorems.hex_5f.hex_bb.Thm_GlobalTheory_Mean4O_symm_multilinear_telescope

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
theorem _root_.solution : ∀ (e : ℕ) (M : Man e) (K : Calc M) (v : K.V) (u : M.Fun), M.Smooth u →
    K.top (v + K.ar u) - K.top v = ∑ i ∈ Finset.range (e + 1),
      M.int (fun l : Fin e => if (l : ℕ) < i then K.c1 (v + K.ar u) else K.c1 v) u := by
  intro e M K v u hu
  unfold Calc.top
  rw [symm_multilinear_telescope K.num K.symm v (K.ar u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K.num_ar u hu]
  congr 1
  funext l
  exact apply_ite _ _ _ _
end GlobalTheory.Mean4O
