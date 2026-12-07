-- Prove2me | solution 2 for GlobalTheory.IsoCols.bar_bar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:25.602099+00:00
-- url     : https://prove2.me/submissions/280eebb9-c203-449c-ad18-93ce68d71d7d

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CharDepth GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.IsoCols
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (H : Host E) (x : 𝓞 E) : H.bar (H.bar x) = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
