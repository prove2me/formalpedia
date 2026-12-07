-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:26.540486+00:00
-- url     : https://prove2.me/submissions/cbad7282-a9b4-4b7f-a19a-9a2cf9733343

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 18 c ↔ (True) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
