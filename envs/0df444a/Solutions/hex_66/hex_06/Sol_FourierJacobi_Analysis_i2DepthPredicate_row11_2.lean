-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:26.644801+00:00
-- url     : https://prove2.me/submissions/3c57fcc4-1833-4c45-9d35-731717a75774

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 11 c ↔ (True) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
