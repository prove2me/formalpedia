-- Prove2me | solution 2 for NevoPeevaHallEngine.takayama_single_vertex_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:01:43.810465+00:00
-- url     : https://prove2.me/submissions/d05d2a59-1a7d-4424-84bd-b09c7d264afb

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_38.hex_9e.Thm_NevoPeevaHallEngine_finSum_indicator_eq
import Theorems.hex_46.hex_67.Thm_NevoPeevaHallEngine_finSum_le_of_pointwise
import Theorems.hex_0b.hex_ed.Thm_NevoPeevaHallEngine_hallContrib_singleWeight_le

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n)
    (v0 : Fin n) (q : Nat) (hq : 1 ≤ q) (Z : Fin n → Bool) :
    hallDefect G (singleWeight v0 (q - 1)) Z ≤ 2 * (q : Int) - 1 - ((q - 1 : Nat) : Int) := by
  have h1 : hallDefect G (singleWeight v0 (q - 1)) Z ≤
      finSum n (fun v => cond (v == v0) ((q - 1 : Nat) : Int) 0) :=
    finSum_le_of_pointwise n _ _ (hallContrib_singleWeight_le G v0 (q - 1) Z)
  rw [finSum_indicator_eq] at h1
  omega
