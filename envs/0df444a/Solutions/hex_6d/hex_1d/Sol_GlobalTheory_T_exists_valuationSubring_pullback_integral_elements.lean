-- Prove2me | solution 1 for GlobalTheory.T.exists_valuationSubring_pullback_integral_elements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:10:03.343285+00:00
-- url     : https://prove2.me/submissions/38c935a8-0cf9-423a-94e5-0bcc195c9c2f

import Mathlib
import Definitions.hex_1a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringPullbackIntegralElements
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_78.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringPullbackIntegralElementsStatement
import Theorems.hex_61.hex_58.Thm_GlobalTheory_K5_exists_valuationSubring_isInt_comap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ j : Ω →+* Ωl, ∃ B : ValuationSubring Ω, ((p : ℕ) : Ω) ∈ B.nonunits ∧ ∀ x, x ∈ B ↔ IsInt p (j x) := by
  first | exact @GlobalTheory.K5.exists_valuationSubring_isInt_comap | exact GlobalTheory.K5.exists_valuationSubring_isInt_comap | (intros; apply GlobalTheory.K5.exists_valuationSubring_isInt_comap <;> assumption)
end _root_.GlobalTheory.T
