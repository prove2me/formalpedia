-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:49.605118+00:00
-- url     : https://prove2.me/submissions/22a591b0-607e-468d-9c87-0c5b8bedc5bb

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 15 p ↔ (p.1 ≤ -2 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
