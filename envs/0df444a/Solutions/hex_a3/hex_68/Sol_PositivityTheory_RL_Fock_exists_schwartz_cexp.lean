-- Prove2me | solution 1 for PositivityTheory.RL.Fock.exists_schwartz_cexp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:27:40.309853+00:00
-- url     : https://prove2.me/submissions/811ad4d1-2666-421c-a636-03ad537d42ec

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_9d.hex_5f.Thm_PositivityTheory_RL_Fock_cis_temperate
import Theorems.hex_40.hex_55.Thm_PositivityTheory_RL_Fock_exists_schwartz_exp_diag
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open scoped Nat
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem solution [FiniteDimensional ℝ E] (B B' : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ x, x ≠ 0 → B x x < 0) :
    ∃ f : SchwartzMap E ℂ, ∀ x, f x = cexp ((B x x : ℝ) + I * (B' x x : ℝ)) := by
  obtain ⟨f, hf⟩ := exists_schwartz_exp_diag B hB
  have hq : (fun x => B' x x).HasTemperateGrowth := by
    have := B'.bilinear_hasTemperateGrowth (Function.HasTemperateGrowth.id (E := E)) (Function.HasTemperateGrowth.id (E := E))
    exact this
  have ht : (fun x => cexp (I * (B' x x : ℝ))).HasTemperateGrowth := cis_temperate.comp hq
  refine ⟨SchwartzMap.smulLeftCLM ℂ (fun x => cexp (I * (B' x x : ℝ))) f, fun x => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, hf, Complex.exp_add, ofReal_exp, smul_eq_mul, mul_comm]
