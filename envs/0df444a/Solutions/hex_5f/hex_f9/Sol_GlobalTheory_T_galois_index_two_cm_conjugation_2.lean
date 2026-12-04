-- Prove2me | solution 2 for GlobalTheory.T.galois_index_two_cm_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:50:22.075688+00:00
-- url     : https://prove2.me/submissions/10f23c35-0076-47fb-b605-dafa3957f031

import Mathlib
import Definitions.hex_44.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugation
import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_69.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugationStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0d.hex_f0.Thm_GlobalTheory_cmType_equiv_fixingSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Formalism.L2.Col.Fields), X.Core → IsGalois ℚ X.E → ∃ (τ₀ : X.Tau) (H : Subgroup (X.E ≃ₐ[ℚ] X.E)) (γ : H ≃ X.Tau) (c : X.E ≃ₐ[ℚ] X.E), H.index = 2 ∧ (∀ g ∈ H, ∀ x ∈ X.Kq, g x = x) ∧ (∀ (h : H) (x : X.E), X.emb (γ h) x = X.emb τ₀ (h.1 x)) ∧ (∀ x, c x = star x) ∧ c ∉ H := by
  first | exact @GlobalTheory.cmType_equiv_fixingSubgroup | exact GlobalTheory.cmType_equiv_fixingSubgroup | (intros; apply GlobalTheory.cmType_equiv_fixingSubgroup <;> assumption)
end _root_.GlobalTheory.T
