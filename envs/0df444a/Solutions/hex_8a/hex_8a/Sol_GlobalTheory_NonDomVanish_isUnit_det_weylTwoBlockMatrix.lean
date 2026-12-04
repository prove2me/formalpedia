-- Prove2me | solution 1 for GlobalTheory.NonDomVanish.isUnit_det_weylTwoBlockMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:29:05.834366+00:00
-- url     : https://prove2.me/submissions/1f719c9c-8b6e-4e8f-909a-46683809a5c0

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
import Theorems.hex_f8.hex_11.Thm_GlobalTheory_NonDomVanish_weylTwoBlockMatrix_mul_weylTwoBlockMatrixInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S]
namespace GlobalTheory.NonDomVanish
theorem _root_.solution (a b : n) (hab : a ≠ b) (y : S) : IsUnit (weylTwoBlockMatrix a b y).det :=
  Matrix.isUnit_det_of_right_inverse (weylTwoBlockMatrix_mul_weylTwoBlockMatrixInv a b hab y)
end GlobalTheory.NonDomVanish
