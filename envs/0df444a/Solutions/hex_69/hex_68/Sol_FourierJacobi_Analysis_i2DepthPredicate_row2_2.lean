-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:22.045549+00:00
-- url     : https://prove2.me/submissions/b28d9723-2848-4249-a069-828443ce5027

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 2 c ↔ (True) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
