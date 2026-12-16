-- Prove2me | solution 1 for GlobalTheory.T.isClassSum_of_adicSum_unit_smul_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:59:06.021597+00:00
-- url     : https://prove2.me/submissions/d6940c88-4b75-478a-83bc-4d4f64ce6b07

import Mathlib
import Definitions.hex_65.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassSumOfAdicSumUnitSmulTerms
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_c3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassSumOfAdicSumUnitSmulTermsStatement
import Theorems.hex_fb.hex_23.Thm_GlobalTheory_Poinc_isClassSum_of_sumI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Poinc GlobalTheory.UT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (bar : O → O) (q s : ℕ) (W : Matrix (Fin s) (Fin s) ℤ) (A : Type) [CommRing A] [IsLocalRing A] (Φ : VPre bar q W A) (y : Φ.Y) (N : ℕ), 1 ≤ N → ∀ (κ : Fin s → Φ.X y) (c : Φ.Q) (V' : Type) [CommRing V'] [IsLocalRing V'] (io : Φ.V y →+* V') (e : V'ˣ) (x : V'), SumI (maximalIdeal V') (fun nu : Fin s → Φ.X y => (e : V') * io (Φ.term y (κ + N • nu) c)) x → Φ.IsClassSum y N κ c io (((e⁻¹ : V'ˣ) : V') * x) := by
  first | exact @GlobalTheory.Poinc.isClassSum_of_sumI | exact GlobalTheory.Poinc.isClassSum_of_sumI | (intros; apply GlobalTheory.Poinc.isClassSum_of_sumI <;> assumption)
end _root_.GlobalTheory.T
