-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.eta_size_le_b_div_27
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:15.638947+00:00
-- url     : https://prove2.me/submissions/e171da0d-12e8-4f76-b54b-67d0bfcb8353

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) : L.etaSz ≤ L.sc.b / 27 := by
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx
  have hx0 : 0 < L.sc.x := by linarith
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hE1 : 1 ≤ L.sc.x ^ L.sc.eps := hL1
  have hb0 : 0 < L.sc.b := by linarith
  have hη := L.etaSz_pos
  have hSc := L.Sc_pos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hEta, -⟩ := S
  have h2 : L.etaSz ≤ L.sc.b / ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3) := hEta.2.1
  have ht1 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hk27 : (27 : ℝ) ≤ (D.R.k : ℝ) ^ 3 := by
    have : (3 : ℝ) ^ 3 ≤ (D.R.k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk3 3
    linarith
  have hf1 : (1 : ℝ) ≤ D.R.f := by rw [hf]; linarith
  have h27 : (27 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 := by
    have a1 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f := by nlinarith
    nlinarith
  exact h2.trans (div_le_div_of_nonneg_left hb0.le (by norm_num) h27)
end Formalism.MainNotions.GlobalTheoryTheory.JDB
