-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.stdHypS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:27.234136+00:00
-- url     : https://prove2.me/submissions/47f7f6eb-4c42-4661-aae9-7226274a99be

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Theorems.hex_88.hex_97.Thm_Formalism_MainNotions_BridgeLemma_stdOfHyp_rec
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Cg cb Cu cT CT C0 Ch Cβ : ℝ) (hCl : 8 ≤ sCl Fm) (hCh : 0 ≤ Ch) (hβ : 2 ≤ Cβ) (hu : Cu ≤ Cβ)
    (hT : CT ≤ Cβ * Ch) (hg : 1 / 8 + 2 * Cg ≤ Cβ * Ch) : PX.StdHypS Fm Cg cb Cu cT CT C0 Ch Cβ := by
  intro Cs Cs'
  obtain ⟨x0, _, h0⟩ := ev_m Fm (max (128 * |Cs|) |Cs'|)
  exact ownEv_intro Fm x0 (fun x hx _ i => stdOfHyp_rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCl hCh hβ hu hT hg
    (le_trans (le_max_left _ _) (h0 x hx i)) (le_trans (le_max_right _ _) (h0 x hx i)))
end Formalism.MainNotions.BridgeLemma
