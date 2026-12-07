-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:03.97153+00:00
-- url     : https://prove2.me/submissions/9c2128f5-943b-4d54-b9eb-bd7b8a879fce

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 18 p ↔ (p.1 ≤ -1 ∧ 0 ≤ p.2.1 ∧ p.2.2 ≤ -1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
