-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_nuRow_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:25:40.406215+00:00
-- url     : https://prove2.me/submissions/510e4988-c738-4082-b6a1-07cba67318d1

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Theorems.hex_58.hex_8e.Thm_P2M_Formalism_MainNotions_DIV_HookProducts_RBCompl3_nuRow_head__9923575e59a7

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
theorem _root_.solution (D : D7) (L : SizeData₂ D) (u u' : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) (r : ℕ)
    (hr : 1 ≤ r ∧ r + 1 < D.R.k) : |DV.nuRow D u j τ r - DV.nuRow D u' j τ r| ≤ L.Sc := by
  have hk : r < D.R.k := by omega
  rw [nuRow_head' D u j τ r hk, nuRow_head' D u' j τ r hk]
  have h1 := L.cloud_u u τ ⟨r, hk⟩ hr.1 hr.2
  have h2 := L.cloud_u u' τ ⟨r, hk⟩ hr.1 hr.2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
