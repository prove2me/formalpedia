-- Prove2me | solution 1 for NesterovODE.WellPosed.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:48:23.950983+00:00
-- url     : https://prove2.me/submissions/4fc21543-8591-4aa1-8e8a-9c0af56c257c

import Mathlib
import Definitions.hex_56.hex_e1.Def_NesterovODE_WellPosed_Setting
import Theorems.hex_bf.hex_d1.Thm_NesterovODE_WellPosed_theorem_1
namespace NesterovODE.WellPosed

/-- Lemma 14, p. 28: existence for the singular ODE. -/
theorem _root_.solution {n : ℕ} (f : E n → ℝ) (x₀ : E n)
    (hf : ∃ L : NNReal, IsFL f L) :
    ∃ X V : ℝ → E n, IsSolution f 3 x₀ X V := by
  first
  | exact ((NesterovODE.WellPosed.theorem_1 f x₀ hf)).1
  | (intros; exact ((NesterovODE.WellPosed.theorem_1 f x₀ hf)).1)
  | (apply NesterovODE.WellPosed.theorem_1 <;> first | assumption | infer_instance)

end NesterovODE.WellPosed
