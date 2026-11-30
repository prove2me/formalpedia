-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.RowFibre.not_dvd_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:10:38.535544+00:00
-- url     : https://prove2.me/submissions/5557f5fb-9068-4bde-80e9-8cecfacdd692

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
import Definitions.hex_08.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxSumRowLiftsDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GlobalTheory.KummerEisensteinGalois
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.RowFibre
namespace GlobalTheory.KummerEisensteinGalois.RowFibre
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (N n : ℕ) (hn : 1 ≤ n) (hpN : ¬ p ∣ N) (x : ℕ)
    (hx : ¬ p ∣ x) (w c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ¬ (((N * p ^ n : ℕ) : ℤ) ∣ c * ((N : ℤ) * x + (p : ℤ) ^ n * w)) := by
  intro h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hpn : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self _ (by omega)
  have h1 : (p : ℤ) ∣ ((N * p ^ n : ℕ) : ℤ) := by
    push_cast; exact Dvd.dvd.mul_left hpn _
  rcases hpz.dvd_or_dvd (h1.trans h) with h3 | h3
  · exact hc h3
  · have h4 : (p : ℤ) ∣ (N : ℤ) * x := (dvd_add_left (Dvd.dvd.mul_right hpn w)).mp h3
    rcases hpz.dvd_or_dvd h4 with h5 | h5
    · exact hpN (Int.natCast_dvd_natCast.mp h5)
    · exact hx (Int.natCast_dvd_natCast.mp h5)
end GlobalTheory.KummerEisensteinGalois.RowFibre
