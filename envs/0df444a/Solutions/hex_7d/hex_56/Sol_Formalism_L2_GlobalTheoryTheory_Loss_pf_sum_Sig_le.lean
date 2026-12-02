-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pf_sum_Sig_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:21.74926+00:00
-- url     : https://prove2.me/submissions/6002280b-51d2-4ef1-98f4-b77e4da684e0

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_b0.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_Loss_Marg_sum_Nv_le
import Theorems.hex_5f.hex_74.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_sum_kapv_le
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_15.hex_76.Thm_Formalism_MainNotions_Lnk_winA
import Theorems.hex_2c.hex_0e.Thm_Formalism_MainNotions_Lnk_winB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (X : G.Inst D L) (K : G.Consts) (hWA : D.host.TT.Nonempty → (G.winA D L.sc).Nonempty)
    (hWB : D.host.TT.Nonempty → (G.winB D K L.sc).Nonempty) (h2 : G.MeanKappaBound X K)
    (p : ℕ) (hc : G.Cand D L K p) :
    ∑ a ∈ G.box D (G.winA D L.sc), ∑ b ∈ G.box D (G.winB D K L.sc), G.Sig X K a b p ≤
      ((G.box D (G.winA D L.sc)).card : ℝ) * ((G.box D (G.winB D K L.sc)).card : ℝ) *
        ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ)) := by
  have hx12 : 0 ≤ L.sc.x ^ (-12 : ℝ) := Real.rpow_nonneg (lt_trans one_pos L.sc.one_lt_alt).le _
  generalize hcc : ((G.box D (G.winA D L.sc)).card : ℝ) * ((G.box D (G.winB D K L.sc)).card : ℝ) = cc
  have hcc0 : 0 ≤ cc := by rw [← hcc]; positivity
  have e2 : ∀ t0 ∈ G.goodReps X p,
      ∑ a ∈ G.box D (G.winA D L.sc), ∑ b ∈ G.box D (G.winB D K L.sc), G.kapv X K a b p t0 ≤
      cc * ((G.Nv X p t0 : ℝ) * L.sc.x ^ (-12 : ℝ)) := by
    intro t0 ht0
    rw [← hcc]
    exact pf_sum_kapv_le X K hWA hWB h2 p hc t0 ht0
  unfold G.Sig
  have e1 : ∀ a ∈ G.box D (G.winA D L.sc), ∑ b ∈ G.box D (G.winB D K L.sc),
      (D.R.m : ℝ) * ∑ t0 ∈ G.goodReps X p, G.kapv X K a b p t0 =
      (D.R.m : ℝ) * ∑ t0 ∈ G.goodReps X p, ∑ b ∈ G.box D (G.winB D K L.sc), G.kapv X K a b p t0 := by
    intro a _
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_comm]
  have e3 : ∑ t0 ∈ G.goodReps X p, cc * ((G.Nv X p t0 : ℝ) * L.sc.x ^ (-12 : ℝ)) ≤
      cc * ((D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h : (∑ t0 ∈ G.goodReps X p, (G.Nv X p t0 : ℝ)) ≤ (D.host.TT.card : ℝ) := by
      exact_mod_cast Marg.sum_Nv_le X p (G.goodReps X p)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hx12) hcc0
  have e4 := mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum e2) e3) (Nat.cast_nonneg D.R.m : (0 : ℝ) ≤ _)
  calc _ ≤ (D.R.m : ℝ) * (cc * ((D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ))) := e4
    _ = _ := by ring
end Formalism.L2.GlobalTheoryTheory.Loss
