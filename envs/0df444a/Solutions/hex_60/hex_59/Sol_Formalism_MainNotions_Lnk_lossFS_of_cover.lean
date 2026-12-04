-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.lossFS_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:32:43.490163+00:00
-- url     : https://prove2.me/submissions/3eae1197-dbbe-4979-9320-8eb644e1543a

import Definitions.hex_07.hex_00.Def_Formalism_SharpRestriction_GlobalSchurBounds_PrvFOfFamilyTheoremTiesEventualIncidenceTransport
import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GlobalSchurBounds_LossesSmallShares
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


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
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (Fm : FamP eps) (eL : ℝ) (h : LossF Fm eL) (hc : Fm.CoverAll) : LossFS Fm eL := by
  obtain ⟨C, x0, hC, hL⟩ := h
  refine ⟨C, max x0 (Fm.x1 + 1), hC, fun x hx hwin => ?_⟩
  obtain ⟨i0, av, bv, h1, h2⟩ := hL x (le_of_max_le_left hx) hwin
  have hx1 : Fm.x1 < x := by linarith [le_of_max_le_right hx]
  have hn : 0 < (Fm.D x i0).R.n := by
    have e1 := (Fm.D x i0).R.two_le_m
    have e2 := (Fm.D x i0).R.m_le_f
    unfold Formalism.BasicNotions.Ranks.n
    omega
  obtain ⟨i1, -, hi1⟩ := hc x hx1 i0 0 av bv hn h1
  exact ⟨i0, av, bv, h1, ⟨i1, hi1⟩, h2⟩
end Formalism.MainNotions.Lnk
