-- Prove2me | solution 1 for gap_semiprime_moebius
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:18:04.986511+00:00
-- url     : https://prove2.me/submissions/b216a303-19ed-4190-84a9-43a88cfc0a63

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    ArithmeticFunction.moebius n = 1 := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hc : p.Coprime (p + k) :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => by
      rcases (Nat.dvd_prime hq).mp hd with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact absurd (by omega) hk
  have h1 : ArithmeticFunction.moebius (p * (p + k)) =
      ArithmeticFunction.moebius p * ArithmeticFunction.moebius (p + k) :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
  rw [ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_prime hq] at h1
  norm_num at h1
  exact h1
