-- Prove2me | solution 1 for GlobalTheory.Ex.GtValues.theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:24:34.986204+00:00
-- url     : https://prove2.me/submissions/fd17e71b-b967-4b6b-a5f7-81018838f495

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Theorems.hex_9d.hex_fc.Thm_GlobalTheory_Ex_GtValues_eq_vF_iff
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.GtValues
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {N : NumD F} (ν : NumOf D F N) (y : Sp F)
namespace GlobalTheory.Ex.GtValues
theorem _root_.solution (a b c : N.A) :
    toStkU y (N.θ a b c) = th D (T := TF (R := R) F) y ν.J (ν.eA a) (ν.eA b) (ν.eA c) :=
  (eq_vF_iff (L := D.P.L) (φ := thφ D.P.A (x3 D.P.A)) (ε := thε) D.cub.t _ (good ν y) _).1 (ν.θ_eq a b c)
end GlobalTheory.Ex.GtValues
