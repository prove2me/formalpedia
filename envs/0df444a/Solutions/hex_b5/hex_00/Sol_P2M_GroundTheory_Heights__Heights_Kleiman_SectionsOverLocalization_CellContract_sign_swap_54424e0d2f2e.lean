-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_sign_swap_54424e0d2f2e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:02.27093+00:00
-- url     : https://prove2.me/submissions/93f08d6f-3ce6-495a-8266-a3d8caf0d0ab

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_26.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_of_ne_a309565ccf21
import Theorems.hex_e7.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_self_aba04919264c
import Theorems.hex_af.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_sign_swap_same_5ba7e716ceed
import Theorems.hex_90.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_sign_swap_lt_9ce5fb2d2306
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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution {I : ∀ k, Finset (ι k)} {p q : Σ k, ι k} (hp : p.2 ∈ I p.1) (hq : q.2 ∈ I q.1)
    (hne : q ≠ p) (hJ : ∀ l, (rem (rem I p) q l).Nonempty) :
    faceSign I p.1 p.2 * faceSign (rem I p) q.1 q.2 =
      -(faceSign I q.1 q.2 * faceSign (rem I q) p.1 p.2) := by
  obtain ⟨k, i⟩ := p
  obtain ⟨k', i'⟩ := q
  rcases lt_trichotomy k k' with h | rfl | h
  · have hb := hJ k
    rw [rem_apply_of_ne _ h.ne, rem_apply_self] at hb
    rw [sign_swap_lt i i' hp h (two_le_card hp hb), neg_neg]
  · have hii : i' ≠ i := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne hii with h | h
    · exact sign_swap_same hq h
    · rw [sign_swap_same hp h, neg_neg]
  · have hb := hJ k'
    rw [rem_apply_self, rem_apply_of_ne _ h.ne] at hb
    exact sign_swap_lt i' i hq h (two_le_card hq hb)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
