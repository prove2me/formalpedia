-- Prove2me | solution 2 for GlobalTheory.EndLoc.IsRAct.toRingAct_op_of_ringAct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:14.482504+00:00
-- url     : https://prove2.me/submissions/f34c14ee-6f34-4fb3-8e23-bf90e15ab0da

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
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
open GlobalTheory GlobalTheory.EndLoc
variable {S : Scheme.{0}} {O : Type} [Ring O]
attribute [instance] ActRep.grp
theorem solution {A : Over S} [GrpObj A] [IsCommMonObj A] (ρ : Out.RingAct A O) (a : O) :
    (IsRAct.op_of_ringAct ρ).toRingAct.act a = ρ.act a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
