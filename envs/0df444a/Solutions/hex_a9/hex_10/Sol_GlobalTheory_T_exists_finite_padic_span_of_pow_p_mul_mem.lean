-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_padic_span_of_pow_p_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:02.926829+00:00
-- url     : https://prove2.me/submissions/7ba46d7a-5b7b-4fc7-8351-d4ababcbf26c

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePadicSpanOfPowPMulMem
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_6d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePadicSpanOfPowPMulMemStatement
import Theorems.hex_9d.hex_cd.Thm_GlobalTheory_GeoFix_exists_fin_span_of_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (d : ℕ) (E : Fin d → Ω), (∀ t, IsInt p (E t) ∧ IsAlgZp p (E t)) → ∀ v : ℕ, ∃ (m : ℕ) (f : Fin m → Ω), (∀ j, IsInt p (f j) ∧ IsAlgZp p (f j)) ∧ ∀ (l : Fin d → ℤ_[p]) (y : Ω), IsInt p y → (p : Ω) ^ v * y = ∑ t, zp Ω (l t) * E t → ∃ μ : Fin m → ℤ_[p], y = ∑ j, zp Ω (μ j) * f j := by
  first | exact @GlobalTheory.GeoFix.exists_fin_span_of_pow_mul | exact GlobalTheory.GeoFix.exists_fin_span_of_pow_mul | (intros; apply GlobalTheory.GeoFix.exists_fin_span_of_pow_mul <;> assumption)
end _root_.GlobalTheory.T
