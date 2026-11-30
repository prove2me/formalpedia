-- Prove2me | solution 1 for Formalism.MainNotions.J.log_zPr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:08.789805+00:00
-- url     : https://prove2.me/submissions/f64e0408-7d44-48d7-9763-6713736af4fe

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Theorems.hex_75.hex_94.Thm_Formalism_MainNotions_J_zPr_pos
import Theorems.hex_a8.hex_4d.Thm_Formalism_MainNotions_J_log_cond_le
import Theorems.hex_98.hex_c5.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_absNorm_ccK_pos
import Theorems.hex_57.hex_47.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_condE_pos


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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (hS : Formalism.MainNotions.SizesAt L) : Real.log (zPr D : ℝ) ≤
    (Real.log 4 + 2 * (2 + 8 * L.sc.eps + L.sc.eps / 100) * Real.log L.sc.x + 2 * L.sc.x ^ (L.sc.eps / 5 + L.sc.eps / 100)) +
      2 * L.sc.L + Real.log P.CccK + L.sc.x ^ (L.sc.eps / 5 + L.sc.eps / 100) := by
  have hc := log_cond_le L hS
  obtain ⟨-, -, -, -, -, -, hQD, -⟩ := hS
  obtain ⟨-, -, -, -, hd, -, -, -⟩ := hQD
  unfold Formalism.MainNotions.szTh at hd
  have hp := P.pde_log
  have hd0 : (0 : ℝ) < (D.host.d : ℝ) := by exact_mod_cast D.host.hyp.2.1.pos
  have hcR : (0 : ℝ) < (LevelStarExponents.condE D : ℝ) := by exact_mod_cast AbsolutelyIrreducibleSpan.condE_pos D
  have hpR : (0 : ℝ) < (D.host.pde : ℝ) := by exact_mod_cast D.host.pde_prime.pos
  have hpR' : (0 : ℝ) < (D.host.pde' : ℝ) := by exact_mod_cast D.host.pde'_prime.pos
  have hNR : (0 : ℝ) < (Ideal.absNorm D.host.ccK : ℝ) := by exact_mod_cast AbsolutelyIrreducibleSpan.absNorm_ccK_pos D
  have hNc : Real.log (Ideal.absNorm D.host.ccK : ℝ) ≤ Real.log P.CccK + L.sc.x ^ (L.sc.eps / 5 + L.sc.eps / 100) := by
    have := Real.log_le_log hNR P.ccK_le
    rw [Real.log_mul P.CccK_pos.ne' hd0.ne'] at this
    linarith
  have h1 : zPr D ≤ LevelStarExponents.condE D * D.host.pde * D.host.pde' * Ideal.absNorm D.host.ccK :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _))
  have h2 : (zPr D : ℝ) ≤ (LevelStarExponents.condE D : ℝ) * D.host.pde * D.host.pde' * Ideal.absNorm D.host.ccK := by exact_mod_cast h1
  have hZ0 : (0 : ℝ) < (zPr D : ℝ) := by exact_mod_cast zPr_pos D
  have h3 := Real.log_le_log hZ0 h2
  rw [Real.log_mul (by positivity) hNR.ne', Real.log_mul (by positivity) hpR'.ne', Real.log_mul hcR.ne' hpR.ne'] at h3
  linarith [hp.1, hp.2]
end Formalism.MainNotions.J
