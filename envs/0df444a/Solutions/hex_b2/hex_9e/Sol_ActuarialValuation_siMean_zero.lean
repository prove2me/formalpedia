-- Prove2me | solution 1 for ActuarialValuation.siMean_zero
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-11T07:03:25.398131+00:00
-- url     : https://prove2.me/submissions/c5510424-b7d8-4689-9740-65780fc70864

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_97.hex_0f.Def_actuarial_siMean
open ActuarialValuation

theorem solution{m : ℕ} (p : Fin m → ℝ) : siMean p (fun _ => 0)=0 := by
  simp [siMean]
