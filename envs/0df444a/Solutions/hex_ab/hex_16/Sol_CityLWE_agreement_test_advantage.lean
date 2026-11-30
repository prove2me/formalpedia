-- Prove2me | solution 1 for CityLWE.agreement_test_advantage
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T22:17:16.775635+00:00
-- url     : https://prove2.me/submissions/6da85a47-bd74-4d07-89b1-49f2e41e41e6

import Definitions.hex_ff.hex_05.Def_CityLWE_AgreementTest
import Theorems.hex_ab.hex_ec.Thm_CityLWE_agreement_bound
import Theorems.hex_42.hex_e6.Thm_CityLWE_agreement_machine
open QAlgorithms.Complexity PPSLattice CityLWE

theorem solution (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (χ : (n : ℕ) → PMF (ZMod (q n)))
    (m : ℕ → ℕ) (hm : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n)))
    (S : RestrictedDec.Adversary) (hS : S.Valid) :
    ∃ m' : ℕ → ℕ, PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m' n)) ∧
    ∃ D : RestrictedDec.Adversary, D.Valid ∧
      ∀ n, (q n : ℝ) ^ n / ((q n : ℝ) ^ n - 1) *
            (searchProb (q n) n (m n) n (χ n) S - 1 / (q n : ℝ) ^ n) ^ 2 - 1 / (2 : ℝ) ^ n ≤
          decisionAdvantage (q n) n (m' n) n (χ n) D := by
  obtain ⟨hm2, L, hL, D, hD, hacc⟩ :=
    agreement_machine q hq_time hq_prime hq_poly m hm S hS
  refine ⟨fun n => m n + m n, hm2, D, hD, fun n => ?_⟩
  have hb := agreement_bound (q n) n (m n) (L n) (hq_prime n).two_le (hL n) (χ n) S
  unfold decisionAdvantage
  rw [hacc, hacc]
  exact hb
