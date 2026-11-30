-- Prove2me | solution 1 for GlobalTheory.T.exists_Lv_of_invariant_Gamma_of_forall_QAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:22.30873+00:00
-- url     : https://prove2.me/submissions/519208ad-44df-4115-94a5-95d461970781

import Mathlib
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniformPoleOrder
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_1c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniformPoleOrderStatement
import Theorems.hex_8a.hex_18.Thm_GlobalTheory_FN_uniform_pole_order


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
theorem _root_.solution : ∀ (E : Subring ℂ) (M : ℕ) (f : ℍ → ℂ), 0 < M → (∀ γ ∈ CongruenceSubgroup.Gamma M, ∀ τ : ℍ, f (γ • τ) = f τ) → (∀ γ : SL(2, ℤ), ∃ w : ℕ, QAll (· ∈ E) M fun τ => DD τ ^ w * f (γ • τ)) → ∃ w : ℕ, Lv E M w f := by
  first | exact @GlobalTheory.FN.uniform_pole_order | exact GlobalTheory.FN.uniform_pole_order | (intros; apply GlobalTheory.FN.uniform_pole_order <;> assumption)
end _root_.GlobalTheory.T
