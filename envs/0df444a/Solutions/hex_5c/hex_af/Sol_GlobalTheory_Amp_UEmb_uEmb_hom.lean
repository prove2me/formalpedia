-- Prove2me | solution 1 for GlobalTheory.Amp.UEmb.uEmb_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:08:17.122471+00:00
-- url     : https://prove2.me/submissions/e008e196-2937-4e6b-b7c4-b0f92b286d74

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Theorems.hex_7d.hex_6e.Thm_GlobalTheory_Amp_UEmb_uEmb_mul
import Theorems.hex_73.hex_1e.Thm_GlobalTheory_Amp_UEmb_uEmb_one
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_Amp_UEmb_uEmb_mem
import Theorems.hex_68.hex_6d.Thm_GlobalTheory_Amp_UEmb_uEmb_inv
import Theorems.hex_b0.hex_65.Thm_GlobalTheory_Amp_UEmb_uEmb_eI
import Theorems.hex_c0.hex_1b.Thm_GlobalTheory_Amp_UEmb_uEmb_esI
import Theorems.hex_08.hex_7a.Thm_GlobalTheory_Amp_UEmb_uEmb_mid
import Theorems.hex_09.hex_08.Thm_GlobalTheory_Amp_UEmb_det_upper
import Theorems.hex_d6.hex_1f.Thm_GlobalTheory_Amp_UEmb_upper_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.UEmb
variable {k r : ℕ} (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))
namespace GlobalTheory.Amp.UEmb
theorem _root_.solution : ∀ k r : ℕ, (∀ u u' : Matrix (Fin r) (Fin r) ℂ, IsUnit u.det → IsUnit u'.det → uEmb k r (u * u') = uEmb k r u * uEmb k r u') ∧ uEmb k r 1 = 1 ∧ (∀ u : Matrix (Fin r) (Fin r) ℂ, IsUnit u.det → uEmb k r u ∈ GG k r ∧ (uEmb k r u)⁻¹ = uEmb k r u⁻¹ ∧ (∀ b : Fin r, uEmb k r u *ᵥ bvec (eI k r b) = ∑ a, u a b • bvec (eI k r a)) ∧ (∀ b : Fin r, uEmb k r u *ᵥ bvec (esI k r b) = ∑ a, star (u⁻¹ b a) • bvec (esI k r a)) ∧ ∀ w, inWb k r w → uEmb k r u *ᵥ w = w) ∧ (∀ x : UT r → ℂ, (upper x).det = 1 ∧ uEmb k r (upper x) ∈ Nset k r) := by
  intro k r
  refine ⟨fun u u' _ _ => uEmb_mul u u', uEmb_one, fun u hu => ⟨uEmb_mem u hu, uEmb_inv u hu,
    fun b => uEmb_eI u b, fun b => uEmb_esI u b, fun w hw => uEmb_mid u w hw⟩,
    fun x => ⟨det_upper x, upper_mem x⟩⟩
end GlobalTheory.Amp.UEmb
