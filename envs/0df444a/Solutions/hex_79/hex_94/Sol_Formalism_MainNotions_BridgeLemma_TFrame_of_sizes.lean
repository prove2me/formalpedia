-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TFrame_of_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:44.843699+00:00
-- url     : https://prove2.me/submissions/9f1e96e6-887a-409e-a05d-b1220c933d07

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_28.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_tfFacts_of
import Theorems.hex_3d.hex_4e.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_tframe
import Theorems.hex_93.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_tf_ev_CL
import Theorems.hex_29.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_ev_k
import Theorems.hex_2f.hex_62.Thm_Formalism_MainNotions_BridgeLemma_ev_m
import Theorems.hex_cc.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_ownEv_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Cg cb Cu cT CT C0 C3 : ℝ) (hCl : 4 ≤ sCl Fm)
    (hA : OwnEv Fm fun C' Cl x i => Hyp0 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 → cTvA (Fm.D x i))
    (h : OwnEv Fm fun C' Cl x i => Hyp0 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 → cTvD (Fm.D x i) C3) :
    PX.TFrame Fm Cg cb Cu cT CT C0 := by
  obtain ⟨x1, HA⟩ := hA
  obtain ⟨x2, H⟩ := h
  obtain ⟨x3, _, H3⟩ := ev_m Fm (2 * C3)
  obtain ⟨x4, H4⟩ := tf_ev_CL Fm Cu
  obtain ⟨x5, _, H5⟩ := ev_k Fm (C0 * Real.exp 8)
  refine ownEv_intro Fm (max x1 (max x2 (max x3 (max x4 x5)))) (fun x hx hx1 i => ?_)
  have hy1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hr1 := le_trans (le_max_right _ _) hx
  have hy2 : x2 ≤ x := le_trans (le_max_left _ _) hr1
  have hr2 := le_trans (le_max_right _ _) hr1
  have hy3 : x3 ≤ x := le_trans (le_max_left _ _) hr2
  have hr3 := le_trans (le_max_right _ _) hr2
  have hy4 : x4 ≤ x := le_trans (le_max_left _ _) hr3
  have hy5 : x5 ≤ x := le_trans (le_max_right _ _) hr3
  intro hyp w
  exact (tfFacts_of hyp).tframe hCl (H3 x hy3 i) (H4 x hy4 hx1 i) (HA x hy1 i hyp) (H x hy2 i hyp) (H5 x hy5 i) w
end Formalism.MainNotions.BridgeLemma
