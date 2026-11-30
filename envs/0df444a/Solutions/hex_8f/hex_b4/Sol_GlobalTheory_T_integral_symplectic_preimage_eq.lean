-- Prove2me | solution 1 for GlobalTheory.T.integral_symplectic_preimage_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:34.230919+00:00
-- url     : https://prove2.me/submissions/cb671b46-0983-4e4e-ac89-31f707d65c65

import Mathlib
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEqStatement
import Theorems.hex_7f.hex_7f.Thm_GlobalTheory_SympChange_setIntegral_vecMul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (γ : Sp g) (D : Set (Fl g)) (φ : Fl g → F), ∫ x in (fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D, φ (x ᵥ* (γ⁻¹).mat) = ∫ x in D, φ x := by
  first | exact @GlobalTheory.SympChange.setIntegral_vecMul_inv | exact GlobalTheory.SympChange.setIntegral_vecMul_inv | (intros; apply GlobalTheory.SympChange.setIntegral_vecMul_inv <;> assumption)
end _root_.GlobalTheory.T
