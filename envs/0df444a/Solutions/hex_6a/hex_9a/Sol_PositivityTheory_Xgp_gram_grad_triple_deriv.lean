-- Prove2me | solution 1 for PositivityTheory.Xgp.gram_grad.triple_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:11:26.091628+00:00
-- url     : https://prove2.me/submissions/69222078-9653-48ee-8058-415f966bcf45

import Mathlib
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.gram_grad
namespace PositivityTheory.Xgp.gram_grad
theorem _root_.solution {n k : ℕ} (G : ℝ → Matrix (Fin n) (Fin n) ℂ) (V : ℝ → Matrix (Fin n) (Fin k) ℂ)
    (G' : Matrix (Fin n) (Fin n) ℂ) (V' : Matrix (Fin n) (Fin k) ℂ) (t : ℝ)
    (hG : ∀ p q, HasDerivAt (fun s => G s p q) (G' p q) t)
    (hV : ∀ p q, HasDerivAt (fun s => V s p q) (V' p q) t) (p q : Fin k) :
    HasDerivAt (fun s => ((V s)ᴴ * G s * V s) p q)
      ((V'ᴴ * G t * V t + (V t)ᴴ * G' * V t + (V t)ᴴ * G t * V') p q) t := by
  have h : HasDerivAt (fun s => ∑ j, (∑ i, star (V s i p) * G s i j) * V s j q)
      (∑ j, ((∑ i, (star (V' i p) * G t i j + star (V t i p) * G' i j)) * V t j q +
        (∑ i, star (V t i p) * G t i j) * V' j q)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine HasDerivAt.fun_mul ?_ (hV j q)
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact HasDerivAt.fun_mul (hV i p).star (hG i j)
  convert h using 1
  · funext s
    simp only [Matrix.mul_apply, conjTranspose_apply]
  · simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_add_distrib, add_mul]
end PositivityTheory.Xgp.gram_grad
