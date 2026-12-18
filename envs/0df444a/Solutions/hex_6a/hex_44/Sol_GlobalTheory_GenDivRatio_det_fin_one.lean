-- Prove2me | solution 1 for GlobalTheory.GenDivRatio.det_fin_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:40:11.974169+00:00
-- url     : https://prove2.me/submissions/17363008-45f3-4db1-9243-dbcecad91055

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_3f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDivisorClassEqOfLocalStatement
import Definitions.hex_f6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoTriangularLineClasses
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
    (b : Module.Basis (Fin 1) R M) (v : Fin 1 → M) : b.det v = b.repr (v 0) 0 := by
  rw [Module.Basis.det_apply, Matrix.det_unique, Module.Basis.toMatrix_apply]; rfl
end GlobalTheory.GenDivRatio
