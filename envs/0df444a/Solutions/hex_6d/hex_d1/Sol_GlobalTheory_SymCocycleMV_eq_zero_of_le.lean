-- Prove2me | solution 1 for GlobalTheory.SymCocycleMV.eq_zero_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:37.368716+00:00
-- url     : https://prove2.me/submissions/7a5740d8-94ab-4f3d-ba7e-1b9b0cbfebfd

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
import Theorems.hex_66.hex_4d.Thm_GlobalTheory_SymCocycleMV_smul_eq_zero_of_not_dvd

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
theorem _root_.solution (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M)
    (hu : ∀ k : ℕ, Nat.Coprime k p → Function.Bijective fun m : M => k • m) (hrel : IsRel n c)
    (x y : Fin d →₀ ℕ) (hx : x ≠ 0) (hxy : x ≤ y) (hy : y ≤ n) (hyn : y ≠ n)
    (hd : ¬ p ∣ ∏ k, (y k).choose (x k)) (h0 : c x = 0) : c y = 0 := by
  by_cases he : x = y
  · rw [← he]; exact h0
  · have hb : y - x ≠ 0 := by
      intro h; exact he (le_antisymm hxy (tsub_eq_zero_iff_le.1 h))
    have h := hrel x (y - x) hx hb (by rwa [add_tsub_cancel_of_le hxy]) (by rwa [add_tsub_cancel_of_le hxy])
    rw [add_tsub_cancel_of_le hxy, h0, smul_zero] at h
    exact smul_eq_zero_of_not_dvd hu hp.out hd h
end GlobalTheory.SymCocycleMV
