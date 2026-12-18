-- Prove2me | solution 1 for InfoCausalityGW.eq_A18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:28:59.54448+00:00
-- url     : https://prove2.me/submissions/78086b13-7543-4d89-b3f4-eeec2e9ad4a1

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples
import Theorems.hex_60.hex_ce.Thm_InfoCausalityGW_lemma_A2
import Theorems.hex_dd.hex_f2.Thm_InfoCausalityGW_lemma_A3

open InfoCausalityGW
open scoped BigOperators
open Classical

/-- **Eq. (A18)** (arXiv:2610.06604v1, p. 16): for every `P ∈ GW_{m−2}` in the `(m, m, 2, 2)`
scenario, `I_mm22(P) ≤ 1/m` (the optimality of `P_m` for `I_mm22` over `GW_{m−2}`). -/
theorem solution (m : ℕ) (hm : 2 ≤ m) (P : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2))
    (hP : P ∈ (GW (m - 2) : Set (Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)))) :
    Imm22 m P ≤ 1 / m := by
  have h2 := InfoCausalityGW.lemma_A2 m hm P hP
  have h3 := InfoCausalityGW.lemma_A3 m hm P hP
  have hm0 : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [le_div_iff₀ hm0]
  linarith
