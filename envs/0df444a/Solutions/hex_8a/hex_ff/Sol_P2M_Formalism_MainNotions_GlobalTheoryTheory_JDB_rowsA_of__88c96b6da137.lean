-- Prove2me | solution 1 for P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of__88c96b6da137
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:36.180123+00:00
-- url     : https://prove2.me/submissions/69bebeb3-675e-416e-b87b-55ff427496a8

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_8c.hex_a6.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_cond
import Theorems.hex_e5.hex_cc.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_rank_m_le_x
import Theorems.hex_e8.hex_bf.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_44
import Theorems.hex_2a.hex_65.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_Sc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_bT
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
import Theorems.hex_74.hex_0f.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_cloud
import Theorems.hex_81.hex_22.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_pi_le_v
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_96.hex_5e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_uN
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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : (44 : ℝ) ^ 4 ≤ L.sc.x) (CY : ℝ)
    (hg : ∀ i : Fin 2, Real.log (D.host.g i : ℝ) ≤ CY * L.sc.L) :
    StandardLattice.RowsA D L.sc CY ((D.s.Del : ℚ) : ℝ) := by
  have hx3 : 3 ≤ L.sc.x := le_trans (by norm_num) hx
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx3
  obtain ⟨h2v, h2k⟩ := ra_cond L S hx3
  obtain ⟨hS0, hSb', hb'b, ha100⟩ := ra_Sc L P S hx
  obtain ⟨c8, c9, c10, c12⟩ := db_cloud L P
  have hpiv := db_pi_le_v D
  have hkN := D.R.m_add_three_le_k
  have hk0 : 0 < D.R.k := by omega
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hbexp : L.sc.b = Real.exp L.sc.L := rfl
  have hSc := L.Sc_eq

  have top : ∀ (u : D.what₂.Word) ρ, StandardLattice.IsTop D ρ → ∃ t : D.host.TT,
      StandardLattice.uN D u ρ 0 = L.aT t + ((D.R.k : ℝ) - 1) / 2 ∧
      StandardLattice.uN D u ρ (D.R.k - 1) = -(L.bT t : ℝ) - ((D.R.k : ℝ) - 1) / 2 := by
    intro u ρ htop
    have htop' : (D.eTau ρ : D.R.GG) ∈ D.host.topPlaces := htop
    unfold Host.topPlaces at htop'
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp htop'
    obtain ⟨a1, a2⟩ := L.top_u ρ ⟨t, ht⟩ hk0 heq.symm
    refine ⟨⟨t, ht⟩, ?_, ?_⟩
    · rw [db_uN u ρ 0 hk0, D.hcW_first u ρ hk0, a1]
    · rw [db_uN u ρ (D.R.k - 1) (by omega), D.hcW_last u ρ hk0, a2]
  refine ⟨?_, hg, ra_44 L S hx, by omega, rank_m_le_x L S, ?_, ?_, ?_⟩
  · have h1 := Real.log_le_log (by linarith [Real.pi_pos]) h2v
    rwa [hbexp, Real.log_exp] at h1
  · have h1 := Real.log_le_log (by linarith) h2k
    rwa [hbexp, Real.log_exp] at h1
  · intro u ρ
    by_cases htop : StandardLattice.IsTop D ρ
    · obtain ⟨t, e1, e2⟩ := top u ρ htop
      rw [e1, e2]
      obtain ⟨w1, w2⟩ := L.aT_win t
      have ha0 : 0 < L.sc.a := by linarith
      have hxa : 1 ≤ L.sc.x ^ (Scale.A / 2) := Real.one_le_rpow hx1 (by unfold Scale.A; norm_num)
      have hden : 3 ≤ (D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2) := by nlinarith
      have h3 : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.a / 3 :=
        div_le_div_of_nonneg_left ha0.le (by norm_num) hden
      have hbT := db_bT L S hx3 t
      linarith
    · obtain ⟨d1, d2, d3⟩ := c12 u ρ htop
      have v0 := (c8 ρ 0 (by omega)).2
      have vk := (c8 ρ (D.R.k - 2) (by omega)).1
      rw [d3]
      rw [← hSc] at v0
      have d2' : StandardLattice.uN D u ρ 0 - StandardLattice.vN D ρ 0 ≤ 2 * L.Sc := by rw [hSc]; linarith
      linarith
  · intro u ρ htop
    obtain ⟨t, e1, e2⟩ := top u ρ htop
    rw [e1, e2, ← hSc]
    obtain ⟨w1, w2⟩ := L.aT_win t
    have hb := L.bT_ge t
    have v0 := (c8 ρ 0 (by omega)).2
    rw [← hSc] at v0
    constructor <;> linarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
