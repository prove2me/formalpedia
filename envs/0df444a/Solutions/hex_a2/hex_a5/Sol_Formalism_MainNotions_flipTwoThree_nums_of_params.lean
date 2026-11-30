-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.nums_of_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:33:55.333184+00:00
-- url     : https://prove2.me/submissions/6045eaea-3e8a-483b-beeb-24dead4f22a0

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_flipTwoThree_base_sizes
import Theorems.hex_e5.hex_00.Thm_Formalism_MainNotions_flipTwoThree_five_le_k
import Theorems.hex_99.hex_a6.Thm_Formalism_MainNotions_flipTwoThree_base_sizes2
import Theorems.hex_13.hex_bc.Thm_Formalism_MainNotions_flipTwoThree_nums_alg
import Theorems.hex_c0.hex_06.Thm_Formalism_MainNotions_flipTwoThree_two_le_rdE
import Theorems.hex_1e.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_log_g_le
import Theorems.hex_e7.hex_f4.Thm_Formalism_MainNotions_flipTwoThree_log_xbv_le
import Theorems.hex_8a.hex_68.Thm_Formalism_MainNotions_flipTwoThree_nums_small
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (Cn cL Cc : ℝ) (hcL : 3 ≤ cL) (hCc : 0 ≤ Cc)
    (hCn1 : 1 ≤ Cn) (hCnc : Cc ≤ Cn) (hCnY : P.CYL + 1 ≤ Cn)
    (hx : 4 ≤ L.sc.x) (hX : L.sc.x ≤ L.sc.X') (hlx : 7 * Real.log L.sc.x ≤ L.sc.L)
    (hn3 : (3 : ℝ) ≤ D.R.n) (hln : Real.log D.R.n ≤ 3 * Real.log L.sc.x)
    (hq : Real.log D.host.q ≤ L.sc.L) (hd : Real.log D.host.d ≤ L.sc.L)
    (hrd : D.host.rdE ≤ 2 * (D.R.n : ℝ) ^ 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d))
    (hdl : |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps)
    (hmL : L.sc.L ≤ D.R.m) (hmK : cL + Cc + 6 * Cn + 9 ≤ D.R.m)
    (u : D.what₂.Word) (hT : Real.log ((D.mem u).A.T : ℝ) ≤ Cc * D.R.m * L.sc.L) :
    Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn L.sc.x L.sc.b (cL * L.sc.L) L.sc.b' L.Sc L.etaSz := by
  obtain ⟨s1, -, -, -, -, s6, s7⟩ := base_sizes P
  obtain ⟨-, r2, r3⟩ := base_sizes2 P hX
  obtain ⟨t1, t2⟩ := nums_small P hn3
  have hl1 : 1 ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hb0 : 0 < L.sc.b := Real.exp_pos _
  have hN1 : (1 : ℝ) ≤ D.R.N D.R.m := by
    have : 1 ≤ D.R.N D.R.m := by unfold Ranks.N; have := five_le_k D.R; omega
    exact_mod_cast this
  have hv1 : 1 ≤ D.host.v := by
    unfold Host.v
    have := two_le_rdE D.host
    linarith
  have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self s7.le (by linarith)
  have hNm4 : (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 4 ≤ L.sc.b' := by
    have : (D.R.m : ℝ) ^ 4 ≤ (D.R.m : ℝ) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 4 ≤ (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 12 :=
      mul_le_mul_of_nonneg_left this (by linarith)
    linarith
  obtain ⟨g0p, g0l⟩ := log_g_le P 0
  obtain ⟨g1p, g1l⟩ := log_g_le P 1
  have hYl : (P.CYL + 1) * L.sc.L ≤ Cn * L.sc.L := mul_le_mul_of_nonneg_right hCnY (by linarith)
  have h3l : 3 * L.sc.L ≤ cL * L.sc.L := mul_le_mul_of_nonneg_right hcL (by linarith)
  have hCl : Cn * L.sc.L ≤ Cn * (cL * L.sc.L) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hCl1 : L.sc.L ≤ Cn * L.sc.L := le_mul_of_one_le_left (by linarith) hCn1
  have hG : Real.log ((D.host.g 0 : ℝ) * D.host.g 1) ≤ 2 * Cn * L.sc.L := by
    rw [Real.log_mul g0p.ne' g1p.ne']
    linarith
  obtain ⟨a1, a2, a3, a4⟩ := nums_alg (D.R.N D.R.m) D.R.m L.sc.L L.sc.b' cL Cc Cn _ _ hN1 (by linarith) hl1 hmL hmK
    hcL hCc hCn1 hT hG hNm4
  refine ⟨hb0, le_trans (log_xbv_le L hlx hln hq hd hrd) h3l, ?_, by linarith, by linarith, ?_, t1, s6, t2, a1, a2, a3,
    ?_, by linarith, hv1, a4⟩
  · calc Real.log (Tu D u : ℝ) ≤ Cc * D.R.m * L.sc.L := hT
      _ ≤ Cn * D.R.m * (cL * L.sc.L) := by
        have : L.sc.L ≤ cL * L.sc.L := by linarith
        gcongr
  · rw [mul_div_cancel_left₀ _ (by linarith : L.sc.x ≠ 0)]
    exact r3
  · rw [← L.logDerivative_at_one_eq]
    refine le_trans hdl ?_
    have : L.sc.x ^ L.sc.eps = L.sc.L := rfl
    rw [this]
    linarith
end Formalism.MainNotions.flipTwoThree
