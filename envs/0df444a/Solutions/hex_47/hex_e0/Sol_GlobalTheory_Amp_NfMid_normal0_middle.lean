-- Prove2me | solution 1 for GlobalTheory.Amp.NfMid.normal0_middle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:48:46.328574+00:00
-- url     : https://prove2.me/submissions/4202282d-9b46-4af7-96bf-f4fe2fd6040f

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Theorems.hex_6b.hex_ce.Thm_GlobalTheory_Amp_NfMid_dmin_inv
import Theorems.hex_1e.hex_c3.Thm_GlobalTheory_Amp_NfMid_isNormal0_inv
import Theorems.hex_ae.hex_44.Thm_GlobalTheory_Amp_NfMid_inWb_mulVec
import Theorems.hex_47.hex_fb.Thm_GlobalTheory_Amp_NfMid_exists_mid
import Theorems.hex_ca.hex_6c.Thm_GlobalTheory_Amp_NfMid_tz_eq
import Theorems.hex_97.hex_e2.Thm_GlobalTheory_Amp_NfMid_dj_pos
import Theorems.hex_5f.hex_dc.Thm_GlobalTheory_Amp_NfMid_mem_hcom_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfMid
variable {k r : ℕ}
variable {j : ℕ} {hj : j ≤ r} {β : Fin r → ℕ} {c : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}
namespace GlobalTheory.Amp.NfMid
theorem _root_.solution : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)), ∀ (g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ), inWb k r z → inWb k r z' → 0 < Tz k r z → IsNormal0 k r hj β c z z' g₀ → Tz k r z' = Tz k r z ∧ (∃ m ∈ UH (Hb k), ∀ w, inWb k r w → g₀ *ᵥ w = mEmb k r m *ᵥ w) ∧ IsNormal0 k r hj β c⁻¹ z' z g₀⁻¹ ∧ 0 < Dj k r hj z z' g₀ ∧ Dj k r hj z' z g₀⁻¹ = Dj k r hj z z' g₀ ∧ (∀ l : Fin (r + 2), ‖Dmin k r z' z g₀⁻¹ l‖ = ‖Dmin k r z z' g₀ l‖) ∧ ∀ w, w ∈ Hcom k r z z' g₀ ⊔ Xsp k r ↔ ∀ a : Fin (r + 1), herm (Hpk k r) w (fvec k r z' a) = 0 :=
  fun _ _ _ _ z z' _ _ _ _ hz' _ h =>
    ⟨tz_eq h, exists_mid h.1 fun _ => inWb_mulVec h, isNormal0_inv h, dj_pos h, dmin_inv z z' h.1 _,
      dmin_inv z z' h.1, mem_hcom_sup h hz'⟩
end GlobalTheory.Amp.NfMid
