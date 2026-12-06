-- Prove2me | solution 2 for GlobalTheory.T.fixesCurve_mul_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:45.8873+00:00
-- url     : https://prove2.me/submissions/346f32dc-9633-4643-a6a4-cab213ca5c55

import Mathlib
import Definitions.hex_52.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesCurveMulCoprime
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_70.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesCurveMulCoprimeStatement
import Theorems.hex_98.hex_78.Thm_GlobalTheory_CompRat_Inertia_fixesCurve_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (m n p : ℕ) (A : ValuationSubring ℂ) (τ : ℂ ≃+* ℂ), p.Prime → (p : ℂ) ∈ A.nonunits → ¬ p ∣ n → Nat.Coprime m n → 3 ≤ m / p ^ m.factorization p → FixesCurve H τ m → (∀ x : ℂ, IsAlgebraic ℚ x → x ∈ A → τ x - x ∈ A.nonunits) → FixesCurve H τ (m * n) := by
  first | exact @GlobalTheory.CompRat.Inertia.fixesCurve_mul | exact GlobalTheory.CompRat.Inertia.fixesCurve_mul | (intros; apply GlobalTheory.CompRat.Inertia.fixesCurve_mul <;> assumption)
end _root_.GlobalTheory.T
