-- Prove2me | solution 1 for GlobalTheory.TautGt.mult_alg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:32:54.667123+00:00
-- url     : https://prove2.me/submissions/a5001247-445d-4862-8408-40144c113c04

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensOfDataFrom
import Definitions.hex_f3.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScaleGenIsGen
import Definitions.hex_fe.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoAdditiveCubicalStructureStatement
import Definitions.hex_9d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoEqOneAlongAxesStatement
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Definitions.hex_0d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalPointTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TautGt
theorem _root_.solution {G : Type} [CommGroup G] (u₁ u₂ L L₁ L₂ t t₁ t₂ cD cT : G) (h1 : L * cD = L₁ * L₂ * cT)
    (h2 : t * cT = t₁ * t₂) : u₁ * u₂ * (L * t) * cD = u₁ * (L₁ * t₁) * (u₂ * (L₂ * t₂)) := by
  calc u₁ * u₂ * (L * t) * cD = u₁ * u₂ * (L * cD) * t := by ac_rfl
    _ = u₁ * u₂ * (L₁ * L₂ * cT) * t := by rw [h1]
    _ = u₁ * u₂ * L₁ * L₂ * (t * cT) := by ac_rfl
    _ = u₁ * u₂ * L₁ * L₂ * (t₁ * t₂) := by rw [h2]
    _ = _ := by ac_rfl
