-- Prove2me | solution 1 for DualFramesAlt.Val.val_prod_one_sub_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:03:41.755166+00:00
-- url     : https://prove2.me/submissions/91a56402-966f-4350-a430-e4199daa1e88

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Theorems.hex_1e.hex_14.Thm_DualFramesAlt_Val_valuation_eq_of_emult
import Theorems.hex_a9.hex_5f.Thm_DualFramesAlt_Val_emult_of_valuation_one
import Theorems.hex_ac.hex_7d.Thm_DualFramesAlt_Val_p_dvd_of_valuation_one
import Theorems.hex_69.hex_66.Thm_DualFramesAlt_Val_emult_zpow_sub_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace DualFramesAlt.Val
open scoped BigOperators
section SlopeTestRemainingChoices
variable {p : ℕ} [hp : Fact p.Prime]
private theorem prime_prime_padicInt : Prime (p : ℤ_[p]) := PadicInt.irreducible_p.prime
end SlopeTestRemainingChoices
end DualFramesAlt.Val
end

set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
namespace DualFramesAlt.Val
theorem _root_.solution {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (u : ℤ_[p]ˣ) (hu1 : ((u : ℤ_[p]) - 1).valuation = 1) (hu0 : (u : ℤ_[p]) - 1 ≠ 0)
    (Ω : Finset ℤ) (h0 : (0 : ℤ) ∉ Ω) :
    (∏ i ∈ Ω, (1 - ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]))).valuation
      = ∑ i ∈ Ω, (1 + padicValNat p i.natAbs) := by
  have hP : Prime (p : ℤ_[p]) := prime_prime_padicInt
  have hdvd := p_dvd_of_valuation_one hu0 hu1
  have he := emult_of_valuation_one hu0 hu1
  have key : ∀ i ∈ Ω, emultiplicity (p : ℤ_[p]) (1 - ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]))
      = ((1 + padicValNat p i.natAbs : ℕ) : ℕ∞) := by
    intro i hi
    rw [← neg_sub, emultiplicity_neg]
    exact emult_zpow_sub_one hodd u hdvd he (fun h => h0 (h ▸ hi))
  apply valuation_eq_of_emult
  rw [Finset.emultiplicity_prod hP, Finset.sum_congr rfl key, Nat.cast_sum]
end DualFramesAlt.Val
