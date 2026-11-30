-- Prove2me | solution 1 for GlobalTheory.T.one_sub_prime_div_zeta_sub_one_mul_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:19.487681+00:00
-- url     : https://prove2.me/submissions/1d9688ad-b447-415f-8fe1-28b19fca2190

import Mathlib
import Definitions.hex_e2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubPrimeDivZetaSubOneMulIsUnit
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_ff.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubPrimeDivZetaSubOneMulIsUnitStatement
import Theorems.hex_fe.hex_3a.Thm_GlobalTheory_K5_one_sub_p_div_zeta_mul_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (j : ℕ), 1 ≤ j → ∀ y : Ω, IsInt p y →
  1 - (p : Ω) / (T.ζ j - 1) * y ≠ 0 ∧ IsInt p (1 - (p : Ω) / (T.ζ j - 1) * y)⁻¹ := by
  first | exact @GlobalTheory.K5.one_sub_p_div_zeta_mul_isUnit | exact GlobalTheory.K5.one_sub_p_div_zeta_mul_isUnit | (intros; apply GlobalTheory.K5.one_sub_p_div_zeta_mul_isUnit <;> assumption)
end _root_.GlobalTheory.T
