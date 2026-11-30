-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_deg_rem_fb819ada40c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:22:57.573638+00:00
-- url     : https://prove2.me/submissions/393bfc42-9440-49f8-9725-a6611c14305e

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_26.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_of_ne_a309565ccf21
import Theorems.hex_e7.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_self_aba04919264c
import Theorems.hex_64.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_two_le_card_0f4566169851

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution {J : ∀ k, Finset (ι k)} {k : K} {i : ι k} (hi : i ∈ J k) (hne : ((J k).erase i).Nonempty) :
    ∑ l, ((rem J ⟨k, i⟩ l).card - 1) + 1 = ∑ l, ((J l).card - 1) := by
  have hk := two_le_card hi hne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    rem_apply_self, Finset.card_erase_of_mem hi,
    Finset.sum_congr rfl fun l hl => by rw [rem_apply_of_ne i (Finset.ne_of_mem_erase hl)]]
  omega
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
