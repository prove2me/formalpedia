-- Prove2me | solution 1 for FactorialHypergraph.modulus_le_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:01:20.34095+00:00
-- url     : https://prove2.me/submissions/ef960924-eae1-4eef-813d-11e09bbd63cd

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_2c.hex_3e.Thm_FactorialHypergraph_CoveringSystem_modulus_pos
import Theorems.hex_5f.hex_a1.Thm_FactorialHypergraph_RainbowCover_log_modulus_eq_weight
import Theorems.hex_af.hex_1b.Thm_FactorialHypergraph_RainbowCover_modulus_pos
import Theorems.hex_2b.hex_8b.Thm_FactorialHypergraph_log_factorial_succ_ge


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L : ℕ} (C : RainbowCover L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL1 : 1 ≤ L) (hlog : 4 / δ ≤ Real.log L)
    (hw : C.weight ≤ (1 - δ) * L * Real.log L) :
    (C.modulus : ℝ) ≤ ((L + 1).factorial : ℝ) ^ (1 - δ / 2) := by
  have hXpos : (0 : ℝ) < ((L + 1).factorial : ℝ) := by exact_mod_cast (L + 1).factorial_pos
  have hMpos : (0 : ℝ) < (C.modulus : ℝ) := by exact_mod_cast C.modulus_pos
  rw [Real.le_rpow_iff_log_le hMpos hXpos, C.log_modulus_eq_weight]
  have hfac : (L : ℝ) * Real.log L - 2 * L ≤ Real.log (((L + 1).factorial : ℝ)) :=
    log_factorial_succ_ge hL1
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hlogpos : (0 : ℝ) < Real.log L := by
    have : (0 : ℝ) < 4 / δ := by positivity
    linarith
  have hkey : δ * Real.log L ≥ 4 := by
    rw [ge_iff_le, ← div_le_iff₀' hδ0]
    exact hlog
  -- `(1 - δ/2) log X ≥ (1 - δ/2)(L log L - 2L) ≥ (1 - δ) L log L ≥ weight`
  have h1 : (1 - δ / 2) * ((L : ℝ) * Real.log L - 2 * L)
      ≤ (1 - δ / 2) * Real.log (((L + 1).factorial : ℝ)) := by
    apply mul_le_mul_of_nonneg_left hfac (by linarith)
  have h2 : (1 - δ) * L * Real.log L ≤ (1 - δ / 2) * ((L : ℝ) * Real.log L - 2 * L) := by
    nlinarith [mul_le_mul_of_nonneg_left hkey (le_of_lt hLpos)]
  linarith
end FactorialHypergraph
