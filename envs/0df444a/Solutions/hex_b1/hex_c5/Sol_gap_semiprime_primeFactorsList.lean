-- Prove2me | solution 1 for gap_semiprime_primeFactorsList
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:28.85872+00:00
-- url     : https://prove2.me/submissions/d6200542-61ce-408c-8991-a03e534f4efb

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (hk : k ≠ 0)
    (h : IsGapSemiprime k n) :
    ∃ p, p.Prime ∧ (p + k).Prime ∧ n = p * (p + k) ∧
      n.primeFactorsList = [p, p + k] := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  refine ⟨p, hp, hq, rfl, ?_⟩
  have hc : p.Coprime (p + k) :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => by
      rcases (Nat.dvd_prime hq).mp hd with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact absurd (by omega) hk
  have hperm : List.Perm (p * (p + k)).primeFactorsList
      (p.primeFactorsList ++ (p + k).primeFactorsList) :=
    Nat.perm_primeFactorsList_mul_of_coprime hc
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at hperm
  simp only [List.cons_append, List.nil_append] at hperm
  exact List.Perm.eq_of_sortedLE (Nat.primeFactorsList_sorted _)
    (by simp [List.sortedLE_iff_pairwise]) hperm
