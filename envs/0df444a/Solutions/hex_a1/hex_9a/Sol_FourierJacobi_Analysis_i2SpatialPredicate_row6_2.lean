-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:39.724464+00:00
-- url     : https://prove2.me/submissions/7b0f09eb-ae39-4b36-8fe4-a53be85d810a

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 6 p ↔ (1 ≤ p.1 ∧ p.2.1 < -2*p.1 ∧ p.1+p.2.1 ≤ p.2.2 ∧ 2*p.2.2 = p.2.1-2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
