-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:07:44.716755+00:00
-- url     : https://prove2.me/submissions/96520b99-8f6d-4cec-95c7-459b7334e6ff

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 23 p ↔ (p.1 ≤ 0 ∧ p.2.1 < -1 ∧ p.2.1 ≤ p.2.2 ∧ 2*p.2.2 ≤ p.2.1-3) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
