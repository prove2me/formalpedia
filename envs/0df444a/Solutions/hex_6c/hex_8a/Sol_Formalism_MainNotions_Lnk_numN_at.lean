-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.numN_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:56:40.313281+00:00
-- url     : https://prove2.me/submissions/929159dc-b134-4f96-be95-abc4cd34650b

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
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hS : SizesAt L) (h3 : 3 ≤ L.sc.x) : NumN_at L := by
  obtain ⟨sN, sM, sK, sKR, sT, sCond, sQD, sTT, sLa, sRho, sBot, sDe2, sLw, sEta, sNodes, sLstar, sDel, sW, sBm,
    sXpp, sG, sPde, sWords⟩ := hS
  obtain ⟨hx, hb, ha, hX, hb'⟩ := sc_pos L.sc
  have hn := one_le_n D.R
  have hb1 := one_le_b L.sc
  have hw1 : 1 ≤ L.sc.w'' D.R.n := le_trans (Real.one_le_sqrt.mpr hb1) sW
  have hxn : 1 ≤ L.sc.x * D.R.n := by nlinarith
  have hwb : L.sc.w'' D.R.n ≤ L.sc.b' := by
    unfold Scale.w''
    exact div_le_self hb'.le hxn
  have ht : (1 : ℝ) ≤ D.R.t := by
    have : 1 ≤ D.R.t := by
      obtain ⟨r, hr⟩ := D.R.t_odd
      omega
    exact_mod_cast this
  have hη0 := L.etaSz_pos
  have hη : L.etaSz ≤ L.sc.w'' D.R.n / L.sc.x := by
    have := P.teta
    nlinarith
  have hwx : L.sc.w'' D.R.n / L.sc.x ≤ L.sc.b' / 3 := by
    rw [div_le_div_iff₀ hx (by norm_num)]
    nlinarith
  have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' / 3 := by
    rw [div_le_div_iff₀ hx (by norm_num)]
    nlinarith
  refine ⟨hw1, le_trans hw1 hwb, by linarith, fun t => ?_⟩
  have hk : (0 : ℝ) < D.R.k := by
    have : 0 < D.R.k := by have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hLa : 0 < L.LaG := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) sLa.1
  have hlog : 0 ≤ Real.log L.sc.x := Real.log_nonneg (by linarith)
  have h2nd : 0 ≤ P.Crho * Real.log L.sc.x * L.LaG / D.R.k :=
    div_nonneg (mul_nonneg (mul_nonneg P.Crho_pos.le hlog) hLa.le) hk.le
  have hx2 : L.sc.x ^ (-2 : ℝ) ≤ 1 / 9 := by
    rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hrho := P.rho_le
  unfold LevelStarExponents.rhoP at hrho
  have hA : LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k ≤ 1 / 36 := by
    have e1 : 4 * LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k =
        4 * (LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) := by ring
    rw [e1] at hrho
    linarith
  have hbT := P.bT_le t
  have e2 : LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k =
      (LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' := by ring
  rw [e2] at hbT
  have h36 : (LevelStarExponents.Nstar L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' ≤ 1 / 36 * L.sc.b' :=
    mul_le_mul_of_nonneg_right hA hb'.le
  linarith
end Formalism.MainNotions.Lnk
