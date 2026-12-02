-- Prove2me | solution 1 for DHRUniq.traceNorm_pureState_sub
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:11.679833+00:00
-- url     : https://prove2.me/submissions/80ccb315-aed6-4035-a38f-7d1159b783b4

import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_45.hex_d9.Thm_AgnosticTNS_Aux_A37_pure_trace_distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open DHRUniq ObliviousRSP WildeQIT

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (ψ φ : ι → ℂ)
    (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) (ε : ℝ) (hε : 1 - ε ≤ ‖∑ z, star (ψ z) * φ z‖ ^ 2) :
    traceNorm (pureState ψ - pureState φ) = 2 * Real.sqrt (1 - ‖∑ z, star (ψ z) * φ z‖ ^ 2) ∧
      2 * Real.sqrt (1 - ‖∑ z, star (ψ z) * φ z‖ ^ 2) ≤ 2 * Real.sqrt ε := by
  constructor
  · exact AgnosticTNS.Aux.A37.pure_trace_distance ψ φ hψ hφ
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
