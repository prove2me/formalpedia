-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.nuRow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:23:32.526668+00:00
-- url     : https://prove2.me/submissions/7f4091ce-8b1b-4627-b038-be69fec63fb0

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Theorems.hex_58.hex_8e.Thm_P2M_Formalism_MainNotions_DIV_HookProducts_RBCompl3_nuRow_head__9923575e59a7
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.HookProducts.RBCompl3
theorem _root_.solution (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) (r : ℕ)
    (hr : 1 ≤ r ∧ r + 1 < D.R.k) : DV.nuRow D u j τ r ≤ L.Sc + DV.wSz D j τ := by
  have hk : r < D.R.k := by omega
  rw [nuRow_head' D u j τ r hk]
  have h1 := L.cloud_u u τ ⟨r, hk⟩ hr.1 hr.2
  have hN1 : r + 1 ≤ D.R.N (j - 1) := le_trans (by omega : r + 1 ≤ D.R.k) (Nat.le_add_right _ _)
  have hN2 : r + 1 ≤ D.R.N j := le_trans (by omega : r + 1 ≤ D.R.k) (Nat.le_add_right _ _)
  have hN1' : (r : ℝ) + 1 ≤ (D.R.N (j - 1) : ℝ) := by exact_mod_cast hN1
  have hN2' : (r : ℝ) + 1 ≤ (D.R.N j : ℝ) := by exact_mod_cast hN2
  have hs : 0 ≤ ((D.R.N (j - 1) : ℝ) + D.R.N j - 1 - 2 * (r : ℝ)) / 2 := by
    apply div_nonneg _ (by norm_num)
    linarith
  linarith [h1.2]
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
