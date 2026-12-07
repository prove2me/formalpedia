-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:26.571709+00:00
-- url     : https://prove2.me/submissions/cef17daf-3cab-4293-9dea-f09eeedef094

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 14 c ↔ (True) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
