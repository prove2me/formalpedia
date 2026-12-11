-- Prove2me | solution 1 for BarbaEhlichWojtas.cmpMon_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:49:03.740188+00:00
-- url     : https://prove2.me/submissions/30c288a4-764f-4a7a-b946-cfc225b09ccd

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_91.hex_7a.Thm_BarbaEhlichWojtas_cmpNat_eq

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution {m1 m2 : Mon} (h : cmpMon m1 m2 = .eq) : m1 = m2 := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  unfold cmpMon at h
  cases h0 : cmpNat a0 b0 <;> rw [h0] at h
  · cases h
  · cases h1 : cmpNat a1 b1 <;> rw [h1] at h
    · cases h
    · cases h2 : cmpNat a2 b2 <;> rw [h2] at h
      · cases h
      · have e0 := cmpNat_eq h0
        have e1 := cmpNat_eq h1
        have e2 := cmpNat_eq h2
        have e3 := cmpNat_eq h
        subst e0; subst e1; subst e2; subst e3; rfl
      · cases h
    · cases h
  · cases h
