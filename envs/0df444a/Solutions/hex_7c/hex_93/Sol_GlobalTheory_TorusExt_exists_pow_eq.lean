-- Prove2me | solution 1 for GlobalTheory.TorusExt.exists_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:00:47.988254+00:00
-- url     : https://prove2.me/submissions/0d96d2c3-c968-4b62-88fd-3fde96ff12b7

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Theorems.hex_f2.hex_b5.Thm_GlobalTheory_TorusExt_exists_pow_eq_of_noetherian
import Theorems.hex_67.hex_c3.Thm_GlobalTheory_TorusExt_exists_pow_eq_of_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable [IsAlgClosed F] {n : ℕ}
namespace GlobalTheory.TorusExt
theorem _root_.solution (hM : MulNSt) (hR : IsNoetherianRing R ∨ PolBaseChangeSt) (hn : n ≠ 0)
    (a : TF (R := R) F ⟶ D.P.A) : ∃ b : TF (R := R) F ⟶ D.P.A, b ^ n = a :=
  hR.elim (fun _ => exists_pow_eq_of_noetherian _ hM D.P hn a) fun hP => exists_pow_eq_of_baseChange _ hM hP D.P hn a
end GlobalTheory.TorusExt
