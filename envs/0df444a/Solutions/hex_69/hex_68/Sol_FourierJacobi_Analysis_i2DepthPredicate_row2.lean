-- Prove2me | solution 1 for FourierJacobi.Analysis.i2DepthPredicate_row2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:46:20.064958+00:00
-- url     : https://prove2.me/submissions/6906ad7c-0ee3-4f9b-a67f-25b67021709d

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates

set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
namespace FourierJacobi.Analysis
theorem _root_.solution (c : ℕ) : i2DepthPredicate 2 c ↔ (True) := Iff.rfl
end FourierJacobi.Analysis
