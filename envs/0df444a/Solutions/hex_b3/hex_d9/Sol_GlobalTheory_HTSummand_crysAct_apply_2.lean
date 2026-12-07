-- Prove2me | solution 2 for GlobalTheory.HTSummand.crysAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:02:06.950512+00:00
-- url     : https://prove2.me/submissions/3badea61-2b90-4ee7-bd5b-d76fc0390341

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTSummand
variable {R' : Type} [CommRing R'] {I : Ideal R'} {S : Scheme.{0}}
theorem solution (κ : DividedPowers I) (t : S ⟶ Sp R') {A : Over S} [GrpObj A] {O : Type} [Ring O]
    (a : GlobalTheory.UPel.HT.OActN O A) (x : O) (h : Crys κ t A) :
    crysAct κ t a x h = (haveI := a.hom x; push κ t (a.act x) h) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
