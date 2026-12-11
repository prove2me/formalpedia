-- Prove2me | solution 1 for SchurWeylQmc.d5_tail_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:11:37.797179+00:00
-- url     : https://prove2.me/submissions/3bad8e52-d45b-4a6d-8280-4a41f86be72f

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (m t : Int) (_ht : t ≥ 1) :
    let a := 2 * m + t
    (t = 1 → 2 * a + t * (2 - t) = 2 * a + 1 ∧ 2 * a + t * (2 - t) > 2 * a) ∧
    (t = 2 → 2 * a + t * (2 - t) = 2 * a) ∧
    (t ≥ 3 → 2 * a + t * (2 - t) < 2 * a) := by
  refine ⟨fun h => by subst h; omega, fun h => by subst h; omega, fun h => ?_⟩
  have h1 : t * (t - 2) ≥ 3 := by
    have hp : (t - 3) * (t - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hid : t * (t - 2) = (t - 3) * (t - 1) + 2 * t - 3 := by grind
    omega
  have hid2 : 2 * (2 * m + t) - (2 * (2 * m + t) + t * (2 - t)) = t * (t - 2) := by grind
  omega
