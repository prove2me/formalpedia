-- Prove2me | solution 1 for GlobalTheory.PrinTwo.dilF_eq_of_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:34:35.206999+00:00
-- url     : https://prove2.me/submissions/a2351652-10ac-43a4-8771-eda2c825351e

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElement
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo
theorem _root_.solution {Φ : k → ℂ} (r R : kˣ)
    (hLC : ∀ x y : k, valuation k y ≤ valuation k (r : k) → Φ (x + y) = Φ x)
    (hCS : ∀ x : k, valuation k (R : k) < valuation k x → Φ x = 0) {z w : k}
    (hz : valuation k z = 1) (hw : valuation k w = 1)
    (hzw : valuation k (w - z) ≤ valuation k (r : k) * (valuation k (R : k))⁻¹) :
    dilF Φ w = dilF Φ z := by
  have hR0 : valuation k (R : k) ≠ 0 := by simp
  funext x
  simp only [dilF]
  by_cases hx : valuation k x ≤ valuation k (R : k)
  · have e : w * x = z * x + (w - z) * x := by ring
    rw [e, hLC]
    rw [map_mul]
    calc valuation k (w - z) * valuation k x
        ≤ (valuation k (r : k) * (valuation k (R : k))⁻¹) * valuation k (R : k) := mul_le_mul' hzw hx
      _ = valuation k (r : k) := by rw [mul_assoc, inv_mul_cancel₀ hR0, mul_one]
  · push_neg at hx
    rw [hCS, hCS]
    · simpa [map_mul, hz] using hx
    · simpa [map_mul, hw] using hx
end GlobalTheory.PrinTwo
