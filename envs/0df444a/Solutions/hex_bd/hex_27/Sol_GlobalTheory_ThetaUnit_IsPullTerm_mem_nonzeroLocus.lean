-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.IsPullTerm.mem_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:23.784391+00:00
-- url     : https://prove2.me/submissions/02c97edf-5294-4aeb-9e34-75635d01bf67

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_3f.hex_e4.Thm_GlobalTheory_ThetaUnit_isPullTerm_iff
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_67.hex_7c.Thm_GlobalTheory_ThetaUnit_isUnit_gs_iff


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {B₀ : Scheme.{0}} {M₀ : LB B₀} {φ : D.P.A.left ⟶ B₀}
  {w : LB.Iso D.P.L (M₀.pull φ)} {th : M₀.Sec}
namespace GlobalTheory.ThetaUnit
namespace IsPullTerm
theorem _root_.solution {t : D.SecB 1 0} (h : IsPullTerm D φ w th t) {y : D.P.A.left}
    (hy : φ y ∈ nonzeroLocus th) : y ∈ nonzeroLocus t := by
  obtain ⟨j₀, hj, hu⟩ := (SectionBaseChange.mem_nonzeroLocus th _).1 hy
  obtain ⟨J, hJ⟩ := exists_good' D.P.isLB y
  have hu' := (isUnit_gs_iff φ y _ hj _).2 hu
  rw [isPullTerm_iff.1 h y J j₀ hJ hj] at hu'
  exact (SectionBaseChange.mem_nonzeroLocus t _).2 ⟨_, hJ.mem _ (𝟙 _), isUnit_of_mul_isUnit_right hu'⟩
end IsPullTerm
end GlobalTheory.ThetaUnit
