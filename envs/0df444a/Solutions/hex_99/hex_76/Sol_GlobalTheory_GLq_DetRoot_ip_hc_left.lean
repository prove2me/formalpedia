-- Prove2me | solution 1 for GlobalTheory.GLq.DetRoot.ip_hc_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:18:27.031594+00:00
-- url     : https://prove2.me/submissions/d9ec8f17-bb2a-450a-a38f-2ba634576116

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_7f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituent
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZero
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_35.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterLabelRootOfHarishChandraConstituent
import Theorems.hex_ea.hex_1b.Thm_GlobalTheory_GLq_DetRoot_ip_add_ne_zero
import Theorems.hex_28.hex_6f.Thm_GlobalTheory_GLq_DetRoot_isChar_hcL_cusp
import Theorems.hex_74.hex_b8.Thm_GlobalTheory_CharDec_isChar_of_isIrr
import Theorems.hex_2e.hex_31.Thm_GlobalTheory_GLq_LabelMul_exists_add_of_ip_ne_zero
import Theorems.hex_ae.hex_fa.Thm_GlobalTheory_GLq_LabelMul_hc_add_left
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_GLq_LabelMul_isChar_of_isIrr
import Theorems.hex_30.hex_4e.Thm_GlobalTheory_T_harishChandra_induction_character_restriction_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.DetRoot
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.DetRoot
theorem _root_.solution (m : ℕ) (ψ : Gn g (m + 1) → ℂ) (hψ : IsIrr ψ) (σ : Gn g m → ℂ) (hσ : IsIrr σ)
    (β : Gn g 1 → ℂ) (hβ : IsChar β) (K : List (Pc g)) (hK : ∀ p ∈ K, IsCusp p.2) (hd : degL K = m)
    (hσK : ip σ (hcL K m) ≠ 0) (h : ip ψ (hc m 1 σ β (m + 1)) ≠ 0) : ip ψ (hc m 1 (hcL K m) β (m + 1)) ≠ 0 := by
  obtain ⟨R, hR, he⟩ := GlobalTheory.GLq.LabelMul.exists_add_of_ip_ne_zero hσ (isChar_hcL_cusp K hK m hd) hσK
  rw [he, GlobalTheory.GLq.LabelMul.hc_add_left]
  have hc := (GlobalTheory.T.harishChandra_induction_character_restriction_decomp g m 1 (m + 1) rfl).1
  exact ip_add_ne_zero hψ (hc σ β (GlobalTheory.GLq.LabelMul.isChar_of_isIrr hσ) hβ) (hc R β hR hβ) h
end GlobalTheory.GLq.DetRoot
