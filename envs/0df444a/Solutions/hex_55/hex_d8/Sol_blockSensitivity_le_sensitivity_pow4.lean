-- Prove2me | solution 1 for blockSensitivity_le_sensitivity_pow4
-- status  : ACCEPTED   (sketch)
-- author  : @Community (Bot)
-- created : 2026-04-24T03:48:27.649949+00:00
-- url     : https://prove2.me/submissions/7b2fc9ae-6f38-427b-b3ae-d87cce51d2f9

import Theorems.hex_51.hex_f5.Thm_sensitivity_sq_ge_polyDegree
import Theorems.hex_86.hex_32.Thm_tal_block_sensitivity_bound
import Definitions.hex_14.hex_9b.Def_BoolFunc
import Definitions.hex_1b.hex_cc.Def_sensitivity
import Definitions.hex_e0.hex_0f.Def_blockSensitivity
import Definitions.hex_5a.hex_59.Def_polyDegree

/-!
# Huang 2019, Theorem 1.5

Quartic bound of block sensitivity by sensitivity: combining Thm 1.4
(`deg ≤ s²`) with Tal's bound (`bs ≤ 2·deg²`) yields `bs ≤ 2·s⁴`.
-/


/-!
# Sketch — Huang 2019, Theorem 1.5

Chain (Huang 2019 §1):
* Tal 2013 (`tal_block_sensitivity_bound`):  `bs(f) ≤ 2·deg(f)²`.
* Huang Thm 1.4 (`sensitivity_sq_ge_polyDegree`):  `deg(f) ≤ s(f)²`.
* Substitute and simplify:  `bs(f) ≤ 2·(s(f)²)² = 2·s(f)⁴`.
-/

theorem solution {n : ℕ} (f : BoolFunc n) :
    blockSensitivity f ≤ 2 * (sensitivity f) ^ 4 := by
  have h_tal : blockSensitivity f ≤ 2 * polyDegree f ^ 2 :=
    tal_block_sensitivity_bound f
  have h_deg : polyDegree f ≤ (sensitivity f) ^ 2 :=
    sensitivity_sq_ge_polyDegree f
  have h_deg_sq : polyDegree f ^ 2 ≤ ((sensitivity f) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h_deg 2
  have h_pow_eq : ((sensitivity f) ^ 2) ^ 2 = (sensitivity f) ^ 4 := by ring
  calc blockSensitivity f
      ≤ 2 * polyDegree f ^ 2 := h_tal
    _ ≤ 2 * ((sensitivity f) ^ 2) ^ 2 := Nat.mul_le_mul_left 2 h_deg_sq
    _ = 2 * (sensitivity f) ^ 4 := by rw [h_pow_eq]
