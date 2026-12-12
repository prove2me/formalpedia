-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.geoTouch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:12:43.523024+00:00
-- url     : https://prove2.me/submissions/bf0eda7d-3782-4ffe-92e4-8aca0bd0171b

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_ff.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_GeoTouch
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_23.hex_ea.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_llPos_mem
import Theorems.hex_ef.hex_e6.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_posOf_add_n
import Theorems.hex_b2.hex_4c.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_shift
import Theorems.hex_53.hex_45.Thm_Formalism_MainNotions_Proposition5Numerics_LL_sub_letters
import Theorems.hex_27.hex_56.Thm_Formalism_MainNotions_Proposition5Numerics_fr_mem_letters
import Theorems.hex_65.hex_ff.Thm_Formalism_MainNotions_Proposition5Numerics_llPos_mem
import Theorems.hex_a3.hex_c5.Thm_Formalism_MainNotions_Proposition5Numerics_posU_fr
import Theorems.hex_95.hex_6f.Thm_Formalism_MainNotions_Proposition5Numerics_posU_le_iff
import Theorems.hex_3d.hex_37.Thm_Formalism_MainNotions_Proposition5Numerics_posU_ll
import Theorems.hex_77.hex_97.Thm_Formalism_MainNotions_Proposition5Numerics_w_lt_posU
import Theorems.hex_0b.hex_ac.Thm_Formalism_MainNotions_Proposition5Numerics_w_mem_letters


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution : GeoTouch := by
  intro n' r _ _ Fr L₁ N₁ hV J _ nL hJ hnL x0 j u hu hx
  have hr : 1 ≤ r := NeZero.pos r
  have hu' : u < (Fr.LLset (segZ j)).card + r := by rw [← hnL]; exact hu
  unfold touchT
  rcases hx with (⟨l, hl, hlt⟩ | ⟨m, hm, hlt⟩) | ⟨m, hm⟩
  · subst hl
    have hl' : l.val < (Fr.LLset (segZ j)).card := by rw [← hnL]; exact l.isLt
    refine ⟨llPos Fr (segZ j) l.val, (LL_sub_letters hV hr _ _ (llPos_mem Fr (segZ j) l.val hl')).1, rfl, ?_⟩
    rw [← posU_ll (Fr := Fr) (segZ j) l.val hl']
    exact (posU_le_iff hV (segZ j) _ _ (by omega) hu').2 (by omega)
  · subst hm
    have hm' := m.isLt
    refine ⟨Fr.fr (segZ j) (r - 1 - m.val), fr_mem_letters hV hr _ _ (by omega), rfl, ?_⟩
    rw [← posU_fr (Fr := Fr) (segZ j) (r - 1 - m.val)]
    refine (posU_le_iff hV (segZ j) _ _ (by omega) hu').2 ?_
    rw [← hnL]
    omega
  · subst hm
    have hm' := m.isLt
    obtain ⟨s, hs, hsh⟩ := DdG.shift Fr hV.2.1 hJ (j - 1)
    rw [sub_add_cancel] at hsh
    refine ⟨Fr.fr (segZ j - 1) (r - 1 - m.val), w_mem_letters hV hr _ _ (by omega), ?_,
      (w_lt_posU hV hr _ _ _ (by omega) hu').le⟩
    show _ = posOf n' (Fr.fr (segZ (j - 1)) (r - 1 - m.val))
    rw [(hsh (r - 1 - m.val)).1]
    rcases hs with rfl | rfl
    · rw [add_zero]
    · rw [DdG.posOf_add_n]
end Formalism.MainNotions.PairMembershipBlocks
