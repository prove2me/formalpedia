-- Prove2me | solution 1 for Formalism.MainNotions.J.log_cond_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:50:05.321557+00:00
-- url     : https://prove2.me/submissions/37c9abe0-4d4c-4166-81a7-4265dc68bea7

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) : Real.log (LevelStarExponents.condE D : ℝ) ≤
    Real.log 4 + 2 * (2 + 8 * L.sc.eps + L.sc.eps / 100) * Real.log L.sc.x + 2 * L.sc.x ^ (L.sc.eps / 5 + L.sc.eps / 100) := by
  obtain ⟨hN, -, -, -, -, -, hQD, -⟩ := hS
  obtain ⟨-, -, hq, -, hd, -, -, -⟩ := hQD
  unfold Formalism.MainNotions.szTh at hq hd
  have hx1 := L.sc.one_lt_alt
  have hn0 : (0 : ℝ) < (D.R.n : ℝ) := by
    have : 0 < D.R.n := by unfold Ranks.n; positivity
    exact_mod_cast this
  have hq0 : (0 : ℝ) < (D.host.q : ℝ) := by exact_mod_cast D.host.hyp.1.pos
  have hd0 : (0 : ℝ) < (D.host.d : ℝ) := by exact_mod_cast D.host.hyp.2.1.pos
  have hlogn : Real.log (D.R.n : ℝ) ≤ (2 + 8 * L.sc.eps + L.sc.eps / 100) * Real.log L.sc.x := by
    have := Real.log_le_log hn0 hN.2
    unfold Formalism.MainNotions.szTh at this
    rwa [Real.log_rpow (by linarith)] at this
  have hcond : (LevelStarExponents.condE D : ℝ) = (D.host.QS : ℝ) * D.host.q * D.host.d := by
    unfold LevelStarExponents.condE; push_cast; ring
  have hQ0 : (0 : ℝ) < (D.host.QS : ℝ) := by exact_mod_cast D.host.QS_pos
  have hQ : Real.log (D.host.QS : ℝ) ≤ 2 * Real.log (D.R.n : ℝ) := by
    have h1 : (D.host.QS : ℝ) ≤ (D.R.n : ℝ) ^ 2 := by exact_mod_cast D.host.QS_le
    have h2 := Real.log_le_log hQ0 h1
    rw [Real.log_pow] at h2
    exact_mod_cast h2
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [hcond, Real.log_mul (by positivity) hd0.ne', Real.log_mul hQ0.ne' hq0.ne']
  linarith
end Formalism.MainNotions.J
