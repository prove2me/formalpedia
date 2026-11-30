-- Prove2me | solution 1 for GlobalTheory.Published.PolExtSt.relAmple_and_kTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:14.456737+00:00
-- url     : https://prove2.me/submissions/cd8f8078-06a2-4abd-bf27-29d92e53aee8

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Theorems.hex_65.hex_73.Thm_GlobalTheory_Published_KernelFiniteFlatSt_kTriv_of_generic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory
open GlobalTheory.Published
open GlobalTheory.Published.PolExtSt
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
namespace GlobalTheory.Published.PolExtSt
theorem _root_.solution (hP : PolExtSt) {A : Over (Sp V)} [GrpObj A] (hA : IsAbelianScheme A) {L : LB A.left}
    (hL : L.IsLB) (hr : Out.Rigidified A L) (hs : Out.Sym A L) {A' : Over (Sp K)} [GrpObj A'] {φ : A'.left ⟶ A.left}
    (h : IsGrpPullback A' A (spMap (algebraMap V K)) φ) {L' : LB A'.left} (hL' : L'.IsLB) (hw : LBIso L' (L.pull φ))
    (ha : Out.RelAmple A' L') (hk : Out.KTriv A' L') : Out.RelAmple A L ∧ Out.KTriv A L :=
  have a := hP.1 V K A hA L hL hr hs A' φ h.1 L' hL' hw ha
  ⟨a, hP.2.kTriv_of_generic hA hL a h hL' hw hk⟩
end GlobalTheory.Published.PolExtSt
