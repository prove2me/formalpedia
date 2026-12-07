-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:39.512489+00:00
-- url     : https://prove2.me/submissions/e261f19f-c392-4670-b8a7-7c046e94ee0c

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 3 p ↔ (1 ≤ p.1 ∧ p.2.1 < -2*p.1 ∧ p.1+p.2.1 ≤ p.2.2 ∧ p.2.1-1 ≤ 2*p.2.2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
