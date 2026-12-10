-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LThProd.natAdd_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:20:56.084569+00:00
-- url     : https://prove2.me/submissions/06288476-911b-4d02-b288-476fd0e90ae6

import Mathlib

theorem solution {m : ℕ} (a : Fin 1) : Fin.natAdd m a = Fin.last m := by
  ext
  simp [Fin.natAdd]
