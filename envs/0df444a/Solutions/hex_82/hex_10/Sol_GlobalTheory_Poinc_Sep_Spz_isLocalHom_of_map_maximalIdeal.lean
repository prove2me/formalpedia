-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.Spz.isLocalHom_of_map_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:23:13.146568+00:00
-- url     : https://prove2.me/submissions/b0447a22-ef32-4537-a2c2-92849fd9ceda

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_6c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadOfTrait
import Definitions.hex_fc.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusSpreadOverTraitSpecialisation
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Spz
theorem _root_.solution {W κ : Type} [CommRing W] [IsLocalRing W] [Field κ] (c : W →+* κ)
    (hc : ∀ x ∈ maximalIdeal W, c x = 0) : IsLocalHom c := by
  constructor
  intro a ha
  by_contra hna
  have := hc a ((IsLocalRing.mem_maximalIdeal a).mpr hna)
  rw [this] at ha
  exact not_isUnit_zero ha
