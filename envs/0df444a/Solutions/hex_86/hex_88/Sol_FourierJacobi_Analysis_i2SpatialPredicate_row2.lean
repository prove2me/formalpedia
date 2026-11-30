-- Prove2me | solution 1 for FourierJacobi.Analysis.i2SpatialPredicate_row2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:46:19.579848+00:00
-- url     : https://prove2.me/submissions/98432f32-24ce-44e7-8b33-f319b597137a

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates

set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
namespace FourierJacobi.Analysis
theorem _root_.solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 2 p ↔ (1 ≤ p.1 ∧ -2*p.1 ≤ p.2.1 ∧ p.2.2 < -p.1) := Iff.rfl
end FourierJacobi.Analysis
