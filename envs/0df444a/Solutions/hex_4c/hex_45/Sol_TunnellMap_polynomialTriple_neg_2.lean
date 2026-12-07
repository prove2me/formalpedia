-- Prove2me | solution 2 for TunnellMap.polynomialTriple_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:37:29.155821+00:00
-- url     : https://prove2.me/submissions/4c50d771-9205-4a44-8345-60a639423984

import Definitions.hex_45.hex_ea.Def_TunnellMap_AffineLattice
import Definitions.hex_a4.hex_52.Def_TunnellMap_Antipodal
import Definitions.hex_a4.hex_0b.Def_TunnellMap_PrimitiveDirection
set_option autoImplicit true
open TunnellMap
open Polynomial
theorem solution (f : ℤ[X]) :
    polynomialTriple (-f) = negTriple (polynomialTriple f) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
