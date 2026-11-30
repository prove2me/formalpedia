-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_bT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:14.082093+00:00
-- url     : https://prove2.me/submissions/38e9ef17-43a7-422c-a815-8bbfba29bf4c

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
import Theorems.hex_44.hex_ff.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_b_pos_d8c9f7f17efc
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
    ∀ t, (L.bT t : ℝ) ≤ 5 / 4 * L.sc.b' := by
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx
  have hx0 : 0 < L.sc.x := by linarith
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hE1 : 1 ≤ L.sc.x ^ L.sc.eps := hL1
  have hb0 : 0 < L.sc.b := by linarith
  have hη := L.etaSz_pos
  have hSc := L.Sc_pos
  have hb'0 := db_b'pos L
  obtain ⟨-, -, -, -, -, -, -, -, hLa, hRho, hBot, -⟩ := S
  intro t
  have h1 : (L.bT t : ℝ) ≤ L.sc.b' + szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k := hBot t
  have h2 : 4 * szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k +
      L.sc.x ^ szTh L * Real.log L.sc.x * L.LaG / D.R.k ≤ L.sc.x ^ (-2 : ℝ) := hRho
  have hLaG : 0 < L.LaG := lt_of_lt_of_le (by linarith) hLa.1
  have h3 : 0 ≤ L.sc.x ^ szTh L * Real.log L.sc.x * L.LaG / D.R.k :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith)) hLaG.le) (by linarith)
  have h4 : L.sc.x ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have e1 : 4 * szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k =
      4 * (szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) := by ring
  have e2 : szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k =
      szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k * L.sc.b' := by ring
  rw [e1] at h2
  rw [e2] at h1
  have h5 : szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k ≤ 1 / 4 := by linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hb'0.le
  linarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
