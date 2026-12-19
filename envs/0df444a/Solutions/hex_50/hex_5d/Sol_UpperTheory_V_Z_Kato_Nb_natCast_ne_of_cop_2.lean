-- Prove2me | solution 2 for UpperTheory.V.Z.Kato.Nb.natCast_ne_of_cop
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:12:12.390878+00:00
-- url     : https://prove2.me/submissions/a2e5cea5-9336-47d9-b5d9-2aee6315f54f

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

theorem solution {l N : ℕ} (hl : l.Prime) (hc : Nat.Coprime l N) : (N : ZMod l) ≠ 0 := by
  intro hz
  exact (Nat.Prime.coprime_iff_not_dvd hl).mp hc ((ZMod.natCast_eq_zero_iff N l).mp hz)
