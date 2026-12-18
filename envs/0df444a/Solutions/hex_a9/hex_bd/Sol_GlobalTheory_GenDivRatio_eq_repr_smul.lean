-- Prove2me | solution 1 for GlobalTheory.GenDivRatio.eq_repr_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:41:18.68494+00:00
-- url     : https://prove2.me/submissions/bbd00596-e826-42ab-8e8a-c037bd4c92a9

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_3f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDivisorClassEqOfLocalStatement
import Definitions.hex_f6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoTriangularLineClasses
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.GenDivRatio
namespace GlobalTheory.GenDivRatio
theorem _root_.solution {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 1) R M) (s : M) : s = b.repr s 0 • b 0 := by
  conv_lhs => rw [← b.sum_repr s]
  rw [Fin.sum_univ_one]
end GlobalTheory.GenDivRatio
