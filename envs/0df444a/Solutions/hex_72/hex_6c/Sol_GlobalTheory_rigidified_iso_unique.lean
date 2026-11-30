-- Prove2me | solution 1 for GlobalTheory.rigidified_iso_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:55:17.459616+00:00
-- url     : https://prove2.me/submissions/b89103ee-cf8b-4959-961f-4700989b38ee

import Mathlib
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Theorems.hex_00.hex_84.Thm_GlobalTheory_iso_eq_of_maps_along_section
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory
theorem _root_.solution (hG : Out.GlobalFnsSt) {S : Scheme.{0}} (P : Out.PolAV S) {B₀ : Scheme.{0}}
    {M₀ : LB B₀} (hM₀ : M₀.IsLB) (φ : P.A.left ⟶ B₀) (w₁ w₂ : LB.Iso P.L (M₀.pull φ))
    (h₁ : w₁.IsGen) (h₂ : w₂.IsGen) (rig : LB.Gen (P.L.pull (eSec P.A)))
    (r₀ : LB.Gen ((M₀.pull φ).pull (eSec P.A)))
    (m₁ : LB.Gen.Maps (LB.linCombIso w₁ (K := PUnit) (fun _ => eSec P.A) (fun _ => 1)) rig r₀)
    (m₂ : LB.Gen.Maps (LB.linCombIso w₂ (K := PUnit) (fun _ => eSec P.A) (fun _ => 1)) rig r₀) :
    w₁ = w₂ :=
  iso_eq_of_maps_along_section (S := S) (exists_chart P.isLB)
    (fun y => (exists_chart hM₀ (φ y)).elim fun j hj => ⟨fun _ => j, mem_pull.2 hj⟩)
    P.A.hom (eSec P.A) (Over.w η[P.A]) (hG _ _ P.isAb).2 h₁ h₂ m₁ m₂
end GlobalTheory
