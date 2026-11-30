-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_xS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:13.630132+00:00
-- url     : https://prove2.me/submissions/71bd444f-180e-47a6-898b-4052148559b7

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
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
    L.sc.x * L.Sc ≤ 3 / 4 * L.sc.w'' D.R.n := by
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx
  have hx0 : 0 < L.sc.x := by linarith
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hE1 : 1 ≤ L.sc.x ^ L.sc.eps := hL1
  have hb0 : 0 < L.sc.b := by linarith
  have hη := L.etaSz_pos
  have hSc := L.Sc_pos
  obtain ⟨-, -, hK, -, -, -, -, -, -, -, -, -, -, -, -, -, hDel, -⟩ := S
  have h4 : (D.R.k : ℝ) * L.Sc ≤ L.sc.w'' D.R.n := hDel.2.2.2.1
  have hk1 : L.sc.x ^ (9 / 2 + 10 * L.sc.eps - szTh L) ≤ (D.R.k : ℝ) := hK.1
  have hth : szTh L = L.sc.eps / 100 := rfl
  have h2 : L.sc.x ^ (2 : ℝ) ≤ L.sc.x ^ (9 / 2 + 10 * L.sc.eps - szTh L) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hth]; linarith [L.sc.eps_pos])
  rw [Real.rpow_two] at h2
  have h3 : 3 * L.sc.x ≤ D.R.k := by nlinarith
  nlinarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
