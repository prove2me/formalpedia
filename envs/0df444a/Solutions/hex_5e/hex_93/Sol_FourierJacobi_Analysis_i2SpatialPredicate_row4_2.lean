-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:39.600486+00:00
-- url     : https://prove2.me/submissions/16d6e183-d10e-49e3-b8d1-b1c919b3a3cd

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 4 p ↔ (1 ≤ p.1 ∧ p.2.1 < -2*p.1 ∧ p.1+p.2.1 ≤ p.2.2 ∧ 2*p.2.2 = p.2.1-2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
