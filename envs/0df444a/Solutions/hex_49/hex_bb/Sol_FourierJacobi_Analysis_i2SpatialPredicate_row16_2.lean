-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:18.953461+00:00
-- url     : https://prove2.me/submissions/99afacdb-f84a-454f-a3ce-c8b185e1aeb0

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 16 p ↔ (p.1 ≤ -2 ∧ p.2.1 = -1 ∧ -1 ≤ p.2.2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
