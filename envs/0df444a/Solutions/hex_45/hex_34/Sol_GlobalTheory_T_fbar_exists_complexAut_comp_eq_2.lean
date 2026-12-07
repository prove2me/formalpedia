-- Prove2me | solution 2 for GlobalTheory.T.fbar_exists_complexAut_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:12:07.02619+00:00
-- url     : https://prove2.me/submissions/46d79128-819e-4fb7-b4ca-8df691e211db

import Mathlib
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FbarExistsComplexAutCompEq
import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FbarExistsComplexAutCompEqStatement
import Theorems.hex_c8.hex_fb.Thm_GlobalTheory_TeichGalois_exists_ringEquiv_comp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (t t' : Formalism.CyclotomicNorms.Fbar g →* ℂ), (∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y) → (∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t' x = t' y → x = y) → ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (t' x) = t x := by
  first | exact @GlobalTheory.TeichGalois.exists_ringEquiv_comp_eq | exact GlobalTheory.TeichGalois.exists_ringEquiv_comp_eq | (intros; apply GlobalTheory.TeichGalois.exists_ringEquiv_comp_eq <;> assumption)
end _root_.GlobalTheory.T
