-- Prove2me | solution 2 for GlobalTheory.T.hodgeTateJump_restrict_finite_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:33.500477+00:00
-- url     : https://prove2.me/submissions/1cf063c2-4a15-40f3-928c-3744b4adc965

import Mathlib
import Definitions.hex_88.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpRestrictFiniteExt
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpRestrictFiniteExtStatement
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_Per_JumpRestrict_jump_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K K' LL : FinExt l) (hle : K.1 ≤ K'.1) (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V), IsCrys (P.PD K) ρ → ∀ (τ' : ↥K'.1 →ₐ[ℚ_[l]] ↥LL.1) (a : ℤ), IsJumpV (P.PD K') (ρ.comp (Subgroup.inclusion (GK_le hle))) τ' a → IsJumpV (P.PD K) ρ (τ'.comp (IntermediateField.inclusion hle)) a := by
  first | exact @GlobalTheory.Per.JumpRestrict.jump_restrict | exact GlobalTheory.Per.JumpRestrict.jump_restrict | (intros; apply GlobalTheory.Per.JumpRestrict.jump_restrict <;> assumption)
end _root_.GlobalTheory.T
