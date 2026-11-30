-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.segment_letter_count_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:41:26.006454+00:00
-- url     : https://prove2.me/submissions/302667b4-b322-4381-ac7d-f505a9eb7dfa

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_row_monotone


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (Cx : Ctx p n' r K O) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution : 0 < Mj Cx.Fr j := by
  have hr : 1 ≤ r := NeZero.one_le
  apply Finset.card_pos.2
  refine ⟨Cx.Fr.fr j (r - 1), Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, le_rfl⟩,
    (Cx.hV.2.2.2.2.1 j (r - 1) (by omega)).1⟩⟩
  have h1 := frame_row_monotone Cx.Fr Cx.L₁ Cx.N₁ Cx.hV (j - 1) (r - 1) (by omega)
  have h2 := Cx.hV.2.2.2.1 (j - 1)
  have h3 := frame_row_monotone Cx.Fr Cx.L₁ Cx.N₁ Cx.hV j (r - 1) (by omega)
  rw [sub_add_cancel] at h2
  omega
end Formalism.MainNotions.G.symbolGeneratorData
