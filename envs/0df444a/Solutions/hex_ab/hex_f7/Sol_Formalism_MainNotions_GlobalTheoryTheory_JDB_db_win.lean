-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_win
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:00:59.549756+00:00
-- url     : https://prove2.me/submissions/28d3d820-01d7-48c6-ad57-527ff9a5f5c6

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
import Theorems.hex_44.hex_ff.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_b_pos_d8c9f7f17efc
import Theorems.hex_9c.hex_7b.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_w
import Theorems.hex_cd.hex_f3.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_b_le_337cb4b96f9b
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_eta_size_le_b_div_27
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_bT
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) (ρ : D.what₂.Tau) (j : ℕ)
    (hj : j < D.R.m) : L.sc.w'' D.R.n ≤ wj D (j + 1) ρ ∧ wj D (j + 1) ρ ≤ 2 * L.sc.b := by
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx
  have hb'0 := db_b'pos L
  obtain ⟨hw0, hwb⟩ := db_w L
  have hb'b := db_b'le L S hx
  have hη27 := eta_size_le_b_div_27 L S hx
  have hη := L.etaSz_pos
  have hx0 : 0 < L.sc.x := by linarith
  have h1 : 1 ≤ j + 1 := by omega
  have h2 : j + 1 ≤ D.R.m := by omega
  by_cases htop : (D.eTau ρ : D.R.GG) ∈ D.host.topPlaces
  · have htop' := htop
    unfold Host.topPlaces at htop'
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp htop'
    obtain ⟨a1, a2⟩ := L.win_top (j + 1) h1 h2 ρ ⟨t, ht⟩ heq.symm
    have hbT := db_bT L S hx ⟨t, ht⟩
    have hbTge := L.bT_ge ⟨t, ht⟩
    have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' / 3 := div_le_div_of_nonneg_left hb'0.le (by norm_num) hx
    have hbx0 : 0 ≤ L.sc.b' / L.sc.x := by positivity
    constructor <;> linarith
  · by_cases hth : (D.eTau ρ : D.R.GG) ∈ D.host.thickPlaces
    · obtain ⟨a1, a2⟩ := L.win_thick (j + 1) h1 h2 ρ hth
      constructor <;> linarith
    · obtain ⟨a1, a2⟩ := L.win_thin (j + 1) h1 h2 ρ ⟨(D.eTau ρ).2, htop, hth⟩
      constructor <;> linarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
