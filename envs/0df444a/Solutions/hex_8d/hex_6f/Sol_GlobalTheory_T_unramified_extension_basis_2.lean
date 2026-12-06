-- Prove2me | solution 2 for GlobalTheory.T.unramified_extension_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:04.022358+00:00
-- url     : https://prove2.me/submissions/b3dc8a82-3c0a-491e-b7ee-0296a0f7b7d3

import Mathlib
import Definitions.hex_78.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasis
import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_ef.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasisStatement
import Theorems.hex_7e.hex_9d.Thm_GlobalTheory_LKRes_ResSplit_KQ_eq_sum_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ), 0 < r → ∀ (ζ : Qr p r), IsPrimitiveRoot (ζ : PadicAlgCl p) (p ^ r - 1) → ∀ x : KQ p K r, ∃ c : Fin r → K, x = ∑ j : Fin r, inclK p K r (c j) * inclQ p K r ζ ^ (j : ℕ) := by
  first | exact @GlobalTheory.LKRes.ResSplit.KQ_eq_sum_pow | exact GlobalTheory.LKRes.ResSplit.KQ_eq_sum_pow | (intros; apply GlobalTheory.LKRes.ResSplit.KQ_eq_sum_pow <;> assumption)
end _root_.GlobalTheory.T
