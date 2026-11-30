-- Prove2me | solution 1 for GlobalTheory.RegSS.UComm.exists_nonisotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:12:06.703849+00:00
-- url     : https://prove2.me/submissions/956a964d-6f8a-47ba-98cd-7552935f3005

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars
import Theorems.hex_25.hex_15.Thm_GlobalTheory_RegSS_UComm_hform_add_left
import Theorems.hex_2d.hex_93.Thm_GlobalTheory_RegSS_UComm_hform_add_right
import Theorems.hex_f1.hex_4b.Thm_GlobalTheory_RegSS_UComm_sigma_hform
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_54.hex_c2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CentralizerTensorForms_hform_eq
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
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.UComm
variable {A : Type} [Field A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.UComm
theorem _root_.solution (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) [CharZero A] {J : Matrix n n A}
    (hH : IsHerm σ J) (hJ : IsUnit J.det) (hn : Nonempty n) : ∃ w, hform σ J w w ≠ 0 := by
  by_contra hall
  push_neg at hall
  obtain ⟨i⟩ := hn
  set x : n → A := Pi.single i 1
  set y : n → A := J⁻¹ *ᵥ Pi.single i 1
  have hsx : (fun k => σ (x k)) = x := by
    funext k; by_cases hk : k = i
    · subst hk; simp [x]
    · simp [x, hk]
  have hxy : hform σ J x y = 1 := by
    rw [hform_eq, hsx, mulVec_mulVec, mul_nonsing_inv _ hJ, one_mulVec]
    simp [x]
  have hyx : hform σ J y x = 1 := by rw [← sigma_hform σ hσ hH, hxy, map_one]
  have h := hall (x + y)
  rw [hform_add_left, hform_add_right, hform_add_right, hall x, hall y, hxy, hyx] at h
  norm_num at h
end GlobalTheory.RegSS.UComm
