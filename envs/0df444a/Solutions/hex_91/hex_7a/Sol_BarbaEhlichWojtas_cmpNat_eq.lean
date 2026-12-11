-- Prove2me | solution 1 for BarbaEhlichWojtas.cmpNat_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:48:47.248349+00:00
-- url     : https://prove2.me/submissions/01159a45-a43b-4717-a08e-5b62e34bc92c

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  cases h1 : Nat.blt a b <;> rw [h1] at h
  · cases h2 : Nat.blt b a <;> rw [h2] at h
    · have ha : ¬ a < b := by intro hlt; have := Nat.blt_eq.mpr hlt; rw [h1] at this; cases this
      have hb : ¬ b < a := by intro hlt; have := Nat.blt_eq.mpr hlt; rw [h2] at this; cases this
      omega
    · cases h
  · cases h
