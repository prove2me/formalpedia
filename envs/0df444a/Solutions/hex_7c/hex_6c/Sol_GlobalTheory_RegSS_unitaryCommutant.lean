-- Prove2me | solution 1 for GlobalTheory.RegSS.unitaryCommutant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:40:26.3458+00:00
-- url     : https://prove2.me/submissions/be11c38b-950c-4e95-8ac6-c4c990ff4e29

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars
import Theorems.hex_25.hex_15.Thm_GlobalTheory_RegSS_UComm_hform_add_left
import Theorems.hex_2d.hex_93.Thm_GlobalTheory_RegSS_UComm_hform_add_right
import Theorems.hex_da.hex_95.Thm_GlobalTheory_RegSS_UComm_hform_smul_left
import Theorems.hex_37.hex_c6.Thm_GlobalTheory_RegSS_UComm_hform_smul_right
import Theorems.hex_be.hex_7c.Thm_GlobalTheory_RegSS_UComm_eigen
import Theorems.hex_75.hex_3e.Thm_GlobalTheory_RegSS_UComm_exists_nonisotropic
import Theorems.hex_ec.hex_20.Thm_GlobalTheory_RegSS_UComm_comb
import Theorems.hex_9f.hex_c5.Thm_GlobalTheory_RegSS_UComm_quad
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS
open UComm
namespace GlobalTheory.RegSS
theorem _root_.solution : UnitaryCommutant := by
  intro A _ _ hA σ hσ n _ _ J hH hJ a hcomm
  letI := hA.toField
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, by ext i; exact isEmptyElim i⟩
  obtain ⟨w, hw⟩ := exists_nonisotropic σ hσ hH hJ hn
  obtain ⟨l, hl⟩ := eigen σ hσ hH a hcomm w hw
  have hw0 : w ≠ 0 := by rintro rfl; simp [hform] at hw
  have hall : ∀ v, a *ᵥ v = l • v := by
    intro v
    have hexp : ∀ c : A, σ c = c → hform σ J (v + c • w) (v + c • w) =
        hform σ J v v + c * (hform σ J v w + hform σ J w v) + c * c * hform σ J w w := by
      intro c hc
      rw [hform_add_left, hform_add_right, hform_add_right, hform_smul_left, hform_smul_left,
        hform_smul_right, hform_smul_right, hc]
      ring
    have hfix : ∀ c : A, (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) → σ c = c := by
      rintro c (rfl | rfl | rfl | rfl) <;> simp [map_ofNat]
    obtain ⟨c, c', hcc, hc, hc', h1, h2⟩ :=
      quad (hform σ J w w) (hform σ J v w + hform σ J w v) (hform σ J v v) hw
    rw [← hexp c (hfix c hc)] at h1
    rw [← hexp c' (hfix c' hc')] at h2
    obtain ⟨μ, hμ⟩ := eigen σ hσ hH a hcomm _ h1
    obtain ⟨μ', hμ'⟩ := eigen σ hσ hH a hcomm _ h2
    exact comb a v w hw0 l μ μ' c c' hcc hl hμ hμ'
  refine ⟨l, ?_⟩
  ext i j
  have := congrFun (hall (Pi.single j 1)) i
  rw [mulVec_single_one] at this
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
end GlobalTheory.RegSS
