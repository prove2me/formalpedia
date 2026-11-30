-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:47:58.034056+00:00
-- url     : https://prove2.me/submissions/d4e05b66-7fc6-4e6b-b079-b5aacfcd8d9b

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) :
    1 ≤ L.sc.L ∧ L.sc.L ≤ L.sc.x ∧ 2 ≤ L.sc.b ∧ (D.R.k : ℝ) ≤ L.sc.b ∧ D.host.v ≤ L.sc.b ∧
      1 ≤ Real.log L.sc.x := by
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨-, -, -, -, -, hCond, hQD, -⟩ := S
  have hx1 := L.sc.one_lt_alt
  have hL1 : 1 ≤ L.sc.L := Real.one_le_rpow hx1.le L.sc.eps_pos.le
  have hLx : L.sc.L ≤ L.sc.x := by
    have : L.sc.x ^ L.sc.eps ≤ L.sc.x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [L.sc.eps_lt])
    rwa [Real.rpow_one] at this
  have hb2 : 2 ≤ L.sc.b := by
    have h1 : L.sc.L + 1 ≤ Real.exp L.sc.L := Real.add_one_le_exp _
    have h2 : L.sc.b = Real.exp L.sc.L := rfl
    linarith
  have hsb : Real.sqrt L.sc.b ≤ L.sc.b := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hq : (1 : ℝ) ≤ D.host.q := by exact_mod_cast D.host.hyp.1.one_lt.le
  have hd : (1 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.one_lt.le
  have hqd : 1 ≤ (D.host.q : ℝ) * D.host.d := by nlinarith
  have hQS : (1 : ℝ) ≤ D.host.QS := by exact_mod_cast D.host.QS_pos
  have hc1 : 1 ≤ szCond L := by unfold szCond; nlinarith
  have ht1 : (1 : ℝ) ≤ D.R.t := by linarith
  have hc36 : szCond L ≤ szCond L ^ 36 := le_self_pow₀ hc1 (by norm_num)
  have ht150 : (D.R.t : ℝ) ≤ (D.R.t : ℝ) ^ 150 := le_self_pow₀ ht1 (by norm_num)
  have hc36' : 1 ≤ szCond L ^ 36 := one_le_pow₀ hc1
  have ht150' : 1 ≤ (D.R.t : ℝ) ^ 150 := one_le_pow₀ ht1
  have hCond' : szCond L ^ 36 * (D.R.t : ℝ) ^ 150 ≤ Real.sqrt L.sc.b := hCond
  have hkb : (D.R.k : ℝ) ≤ L.sc.b := by nlinarith
  have hvb : D.host.v ≤ L.sc.b := by
    obtain ⟨-, -, -, -, -, -, -, hrd⟩ := hQD
    have hs : Real.sqrt ((D.host.q : ℝ) * D.host.d) ≤ (D.host.q : ℝ) * D.host.d := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h1 : D.host.v ≤ szCond L := by
      unfold Host.v szCond
      nlinarith
    nlinarith
  have hlx : 1 ≤ Real.log L.sc.x := by
    have h1 : Real.exp 1 ≤ L.sc.x := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  exact ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩
end Formalism.MainNotions.GlobalTheoryTheory.JDB
