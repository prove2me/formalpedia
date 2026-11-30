-- Prove2me | solution 1 for FourBlockIP350.Main.uniform_idp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:13:28.52069+00:00
-- url     : https://prove2.me/submissions/0921c4ac-b81c-4f4f-ac12-6f3715c3ac0d

import Theorems.hex_d6.hex_e0.Thm_FourBlockIP350_Main_IDP_idpPeriod_spec
import Theorems.hex_ea.hex_07.Thm_FourBlockIP350_Main_IDP_idpPeriod_computable

open FourBlockIP350.Main

theorem solution :
    ∃ N : ℕ → ℕ → ℕ, ComputablePairFunction N ∧
    ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ k Δ : ℕ, 0 < k → 0 < Δ →
      0 < N k Δ ∧ N k Δ ≤ 2 ^ (C * (k * Δ) ^ (c * k^2)) ∧
      UniformDilation k Δ (N k Δ) :=
  ⟨idpPeriod, IDP.idpPeriod_computable, IDP.idpPeriod_spec⟩
