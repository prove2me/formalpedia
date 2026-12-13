-- Prove2me | solution 2 for FourierJacobi.Analysis.i1r10Equiv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.48695+00:00
-- url     : https://prove2.me/submissions/22d555c1-a3bc-492a-9f11-55364cf3720e

import Mathlib
import Definitions.hex_2f.hex_c5.Def_FourierJacobi_Analysis_MasterSeries
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
theorem solution (a b c : ℕ) :
    (i1r10Equiv (a,b,c)).val = (-(a : ℤ),-(b : ℤ)-1,-(b : ℤ)-(c : ℤ)-2) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
