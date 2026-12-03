-- Prove2me | solution 1 for APFPaper5.K2.Foundation.recorded_states_triangle_r2
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T22:56:34.514267+00:00
-- url     : https://prove2.me/submissions/b1cbb036-918a-48d4-98d4-490068060733

import Theorems.hex_7c.hex_5d.Thm_APFPaper5_K1_Foundation_atomTable_triangle

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
universe uX uD uW

theorem solution {X : Type uX} {D : Type uD} {W : Type uW} [Fintype W]
    (w : W → ℝ) (hw : ∀ a, 0 ≤ w a) (keeps : Finset D → W → Bool)
    (reads : D → X → Bool) (S : Finset D) (x y z : X) :
    let held := fun t : X => S.filter (fun i => reads i t = true)
    let recorded := fun (t : X) (a : W) => ind (keeps (held t) a)
    let form := fun (u v : W → ℝ) => ∑ a, w a * (u a * v a)
    form (recorded x) (recorded y) + form (recorded x) (recorded z) -
      form (recorded y) (recorded z) ≤ form (recorded x) (recorded x) := by
  exact APFPaper5.K1.Foundation.atomTable_triangle w hw (fun (t : X) a => keeps (S.filter (fun i => reads i t = true)) a) x y z
