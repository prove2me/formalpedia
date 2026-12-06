-- Prove2me | solution 2 for GlobalTheory.T.norm_sum_frobenius_gcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T23:25:58.788704+00:00
-- url     : https://prove2.me/submissions/76cb565e-b20d-4b5e-8062-1eb5cfb49c34

import Mathlib
import Definitions.hex_93.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumFrobeniusGcd
import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumFrobeniusGcdStatement
import Theorems.hex_96.hex_e3.Thm_GlobalTheory_LKRes_ResSplit_spread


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (f r : ℕ), qK p K = p ^ f → 0 < r → ∀ (ζ : PadicAlgCl p), ζ ^ (p ^ r - 1) = 1 → ∀ (c : Fin r → K) (s : ℕ), ∃ i < Nat.gcd f r, ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ s) ^ (j : ℕ)‖ = ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ i) ^ (j : ℕ)‖ := by
  first | exact @GlobalTheory.LKRes.ResSplit.spread | exact GlobalTheory.LKRes.ResSplit.spread | (intros; apply GlobalTheory.LKRes.ResSplit.spread <;> assumption)
end _root_.GlobalTheory.T
