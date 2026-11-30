-- Prove2me | solution 1 for GlobalTheory.Ex.GtValues.pt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:23:06.993414+00:00
-- url     : https://prove2.me/submissions/35392a3c-241c-4947-95d1-2bf38591e5ec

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
theorem _root_.solution (g : GtPtF D F) (c : N.Gt) :
    ν.Pt g c ↔ ν.eA c.b = g.b ∧ ∀ χ, toStkU y (c.s χ) = val (g.s (ν.eX χ)) (𝟙 _) y ν.J :=
  and_congr Iff.rfl (forall_congr' fun _ => eq_vF_iff _ _ (good ν y) _)
end GlobalTheory.Ex.GtValues
