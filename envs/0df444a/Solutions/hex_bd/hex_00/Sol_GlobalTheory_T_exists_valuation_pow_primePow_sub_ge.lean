-- Prove2me | solution 1 for GlobalTheory.T.exists_valuation_pow_primePow_sub_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:28:38.007133+00:00
-- url     : https://prove2.me/submissions/5e0dff9c-51af-4cc6-93ca-3b8d6aab2069

import Mathlib
import Definitions.hex_fc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationPowPrimePowSubGe
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_f5.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationPowPrimePowSubGeStatement
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_PowLim_pow_prime_pow_close


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (v : AddValuation C (WithTop ℝ)) (p : ℕ), p.Prime → v (p : C) = 1 → ∀ x y : C, IsIntV v x → IsIntV v y → 0 < v (x - y) → ∀ r : ℝ, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → (r : WithTop ℝ) ≤ v (x ^ p ^ N - y ^ p ^ N) := by
  first | exact @GlobalTheory.PowLim.pow_prime_pow_close | exact GlobalTheory.PowLim.pow_prime_pow_close | (intros; apply GlobalTheory.PowLim.pow_prime_pow_close <;> assumption)
end _root_.GlobalTheory.T
