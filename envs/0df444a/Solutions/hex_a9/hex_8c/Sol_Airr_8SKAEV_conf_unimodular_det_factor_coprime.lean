-- Prove2me | solution 1 for Airr_8SKAEV.conf_unimodular_det_factor_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:49:30.679+00:00
-- url     : https://prove2.me/submissions/6c6c432c-d6be-482b-a38d-87c355c7f877

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (p q c : Int) (hp : p ∣ q) :
    Int.gcd p (1 - c * q) = 1 := by
  rcases hp with ⟨k, rfl⟩
  have hdvd : (Int.gcd p (1 - c * (p * k)) : Int) ∣ 1 := by
    have h1 : (Int.gcd p (1 - c * (p * k)) : Int) ∣ p := Int.gcd_dvd_left p (1 - c * (p * k))
    have h2 : (Int.gcd p (1 - c * (p * k)) : Int) ∣ (1 - c * (p * k)) := Int.gcd_dvd_right p (1 - c * (p * k))
    have h3 : (Int.gcd p (1 - c * (p * k)) : Int) ∣ c * (p * k) := by
      have : p ∣ c * (p * k) := ⟨c * k, by rw [Int.mul_left_comm]⟩
      exact Int.dvd_trans h1 this
    have h4 := Int.dvd_add h2 h3
    have hsum : 1 - c * (p * k) + c * (p * k) = 1 := by omega
    rwa [hsum] at h4
  have hnat : Int.gcd p (1 - c * (p * k)) ∣ 1 := Int.ofNat_dvd.mp hdvd
  exact Nat.eq_one_of_dvd_one hnat
