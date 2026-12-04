-- Prove2me | solution 1 for GlobalTheory.SymCocycleMV.not_dvd_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:39.014144+00:00
-- url     : https://prove2.me/submissions/529839e4-728a-45ed-81d4-bdf13ee61022

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymCocycleMV
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M] {d : ℕ}
namespace GlobalTheory.SymCocycleMV
theorem _root_.solution (f : Fin d → ℕ) (h : ∀ k, ¬ p ∣ f k) : ¬ p ∣ ∏ k, f k := by
  intro hd
  obtain ⟨k, -, hk⟩ := (Prime.dvd_finset_prod_iff hp.out.prime f).1 hd
  exact h k hk
end GlobalTheory.SymCocycleMV
