-- Prove2me | solution 1 for GlobalTheory.TorusExt.exists_qkPt_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:14:35.919831+00:00
-- url     : https://prove2.me/submissions/aef0b452-c1b5-4d04-8fc5-24de35f78676

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Theorems.hex_4d.hex_85.Thm_GlobalTheory_TorusExt_exists_nsmul_eq_of_pow_eq
import Theorems.hex_87.hex_61.Thm_GlobalTheory_TorusExt_iota_b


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
theorem _root_.solution (hB : D.TauBimult) (hn : n ≠ 0) (y : D.X) {b : TF (R := R) F ⟶ D.P.A}
    (hb : b ^ n = DegPre.cF D F y) : ∃ q : QkPt D F n, q.y = y ∧ q.g.b = b := by
  obtain ⟨g, e, h⟩ := exists_nsmul_eq_of_pow_eq hn (iota hB F y) (hb.trans (iota_b hB y).symm)
  exact ⟨qkMk hB y g h, rfl, e⟩
end GlobalTheory.TorusExt
