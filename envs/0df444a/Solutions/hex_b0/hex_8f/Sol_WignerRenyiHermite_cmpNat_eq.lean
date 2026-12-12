-- Prove2me | solution 1 for WignerRenyiHermite.cmpNat_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:25:09.89624+00:00
-- url     : https://prove2.me/submissions/7d94b8b6-e46c-494a-8495-114ce7e84246

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  cases h1 : Nat.blt a b <;> rw [h1] at h
  · cases h2 : Nat.blt b a <;> rw [h2] at h
    · have ha : ¬ a < b := by intro hlt; have := Nat.blt_eq.mpr hlt; rw [h1] at this; cases this
      have hb : ¬ b < a := by intro hlt; have := Nat.blt_eq.mpr hlt; rw [h2] at this; cases this
      omega
    · cases h
  · cases h
