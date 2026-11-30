-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.winE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:03:14.930786+00:00
-- url     : https://prove2.me/submissions/2f33d87b-3875-4101-ac3e-6367c6c76348

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos
import Theorems.hex_52.hex_ea.Thm_Formalism_MainNotions_Lnk_one_le_n
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (sN : SizeN L) (sQD : SizeQD L) (h3 : 3 ≤ L.sc.x)
    (hE5 : L.sc.x ^ (5 : ℝ) ≤ Real.exp (1 / 2 * L.sc.x ^ L.sc.eps))
    (hE6 : 2 ≤ L.sc.x ^ (L.sc.eps - (L.sc.eps / 5 + szTh L))) :
    0 ≤ L.La ∧ L.La ≤ 2 * L.sc.x ^ L.sc.eps := by
  obtain ⟨hx, hb, ha, -, -⟩ := sc_pos L.sc
  obtain ⟨-, -, hq, -, hd, -, hrd1, hrd2⟩ := sQD
  have hrd0 : 0 < D.host.rdE := by linarith
  have ha1 : 1 ≤ L.sc.a := by
    have := one_le_b L.sc
    unfold Scale.a; nlinarith
  constructor
  · unfold SizeData₂.La
    apply Real.log_nonneg
    nlinarith
  have hq0 : (0 : ℝ) < D.host.q := by exact_mod_cast D.host.hyp.1.pos
  have hd0 : (0 : ℝ) < D.host.d := by exact_mod_cast D.host.hyp.2.1.pos
  have hn0 : (0 : ℝ) < D.R.n := lt_of_lt_of_le one_pos (one_le_n D.R)
  have hloga : Real.log L.sc.a = Real.log L.sc.x + L.sc.x ^ L.sc.eps := by
    unfold Scale.a Scale.b Scale.L
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hsq : 0 < Real.sqrt ((D.host.q : ℝ) * D.host.d) := Real.sqrt_pos.mpr (mul_pos hq0 hd0)
  have hlx : 0 ≤ Real.log L.sc.x := Real.log_nonneg L.sc.one_lt_alt.le
  have hxe : 0 < L.sc.x ^ (L.sc.eps / 100) := Real.rpow_pos_of_pos hx _
  have hlogrd : Real.log D.host.rdE ≤ Real.log 2 + Real.log D.R.n + L.sc.eps / 100 * Real.log L.sc.x +
      (Real.log D.host.q + Real.log D.host.d) / 2 := by
    have hrd3 : D.host.rdE ≤ 2 * (D.R.n : ℝ) * L.sc.x ^ (L.sc.eps / 100) * Real.sqrt ((D.host.q : ℝ) * D.host.d) :=
      hrd2.trans (mul_le_mul_of_nonneg_right (by linarith [L.QS_tie]) hsq.le)
    have h := Real.log_le_log hrd0 hrd3
    rw [Real.log_mul (by positivity) hsq.ne', Real.log_mul (by positivity) hxe.ne',
      Real.log_mul (by norm_num) hn0.ne', Real.log_rpow hx,
      Real.log_sqrt (mul_pos hq0 hd0).le, Real.log_mul hq0.ne' hd0.ne'] at h
    exact h
  have hlogn : Real.log D.R.n + L.sc.eps / 100 * Real.log L.sc.x ≤ 3 * Real.log L.sc.x := by
    have h := Real.log_le_log hn0 sN.2
    rw [Real.log_rpow hx] at h
    have h' : (2 + 8 * L.sc.eps + szTh L + L.sc.eps / 100) * Real.log L.sc.x ≤ 3 * Real.log L.sc.x :=
      mul_le_mul_of_nonneg_right (by unfold szTh; linarith [L.sc.eps_lt]) hlx
    linarith
  have h5 : 5 * Real.log L.sc.x ≤ 1 / 2 * L.sc.x ^ L.sc.eps := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx _) hE5
    rwa [Real.log_rpow hx, Real.log_exp] at h
  have hlog2 : Real.log 2 ≤ Real.log L.sc.x := Real.log_le_log (by norm_num) (by linarith)
  have h6 : 2 * L.sc.x ^ (L.sc.eps / 5 + szTh L) ≤ L.sc.x ^ L.sc.eps := by
    have e : L.sc.x ^ L.sc.eps =
        L.sc.x ^ (L.sc.eps - (L.sc.eps / 5 + szTh L)) * L.sc.x ^ (L.sc.eps / 5 + szTh L) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hE6 (Real.rpow_nonneg hx.le _)
  unfold SizeData₂.La
  rw [Real.log_mul ha.ne' hrd0.ne', hloga]
  linarith
end Formalism.MainNotions.Lnk
