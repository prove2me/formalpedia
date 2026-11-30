-- Prove2me | solution 1 for GlobalTheory.EndLoc.HomFixGlue.homFixFunctor_map_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:17:08.826141+00:00
-- url     : https://prove2.me/submissions/b4ba34d4-3335-452e-9abb-95f70ea42157

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_18.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRepresentableOfCover
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixFunctorMapVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.HomFixGlue
variable {S : Scheme.{0}}
variable (A B : Over S) [GrpObj A] [GrpObj B]
variable (L : LB A.left) (M : LB B.left)
namespace GlobalTheory.EndLoc.HomFixGlue
theorem _root_.solution {T T' : Scheme.{0}ᵒᵖ} (c : T ⟶ T') (p : (homFixFunctor A B L M).obj T) :
    ((homFixFunctor A B L M).map c p).1 = basePair A B c.unop p.1 := rfl
end GlobalTheory.EndLoc.HomFixGlue
