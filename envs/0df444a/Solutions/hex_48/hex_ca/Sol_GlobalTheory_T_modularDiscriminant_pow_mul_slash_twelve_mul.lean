-- Prove2me | solution 1 for GlobalTheory.T.modularDiscriminant_pow_mul_slash_twelve_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:14.628997+00:00
-- url     : https://prove2.me/submissions/54b861db-f890-4703-b02f-5f8b91396431

import Mathlib
import Definitions.hex_3e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularDiscriminantPowMulSlashTwelveMul
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularDiscriminantPowMulSlashTwelveMulStatement
import Theorems.hex_34.hex_37.Thm_GlobalTheory_disc_pow_mul_slash


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (w : ℕ) (f : ℍ → ℂ) (γ : SL(2, ℤ)), ((fun τ => DD τ ^ w * f τ) ∣[((12 * w : ℕ) : ℤ)] γ) = fun τ => DD τ ^ w * f (γ • τ) := by
  first | exact @GlobalTheory.disc_pow_mul_slash | exact GlobalTheory.disc_pow_mul_slash | (intros; apply GlobalTheory.disc_pow_mul_slash <;> assumption)
end _root_.GlobalTheory.T
