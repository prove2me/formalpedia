-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.aTopPt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:27.033772+00:00
-- url     : https://prove2.me/submissions/5a0925b7-6d95-4b7a-9562-10863f36a131

import Definitions.hex_9f.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_WindowEntryLeTwoMulA
import Definitions.hex_84.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMSizeOf
import Theorems.hex_a0.hex_ce.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_topA_mem_Wl
import Theorems.hex_62.hex_fd.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cbox_eq
import Theorems.hex_45.hex_f1.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_ovr_mem
import Theorems.hex_65.hex_96.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_uTop_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {dl : DCl X} {a : Fin X.s → ℕ} (ha : a ∈ cbox C0 CE1 CE2 X dl) :
    aTopPt C0 CE1 CE2 X dl a ∈ cbox C0 CE1 CE2 X dl := by
  have hbox := cbox_eq C0 CE1 CE2 X dl a ha
  have hW : a ∈ Fintype.piFinset (Wl C0 CE1 CE2 X dl) := hbox ▸ ha
  rw [hbox]
  exact ovr_mem _ (uTop_inj C0 CE1 CE2 X) _ a _ hW (Fintype.mem_piFinset.2 fun i => topA_mem_Wl ha _)
end Formalism.MainNotions.G.SymmetricFormBlocks
