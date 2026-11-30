-- Prove2me | solution 1 for GlobalTheory.GtAnModel.rep_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:09:10.741126+00:00
-- url     : https://prove2.me/submissions/5c388a2c-a7f3-4780-ac77-b0d05bc3aeae

import Mathlib
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_AnalyticTorusPointBaseEqHolUnifEx
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_AnArc_e_mul_intCast
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtAnModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPts GlobalTheory.ToricData GlobalTheory.ToricDict GlobalTheory.HostModel Out.Inh Out.InhTate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} (c : Coeff l)
  [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
namespace GlobalTheory.GtAnModel
theorem _root_.solution (v : HypLattice H) : letI := H.starRing
    (model c c.F.val.toRingHom).Rep l.M ((arcIn c ℂ c.F.val.toRingHom).eta v)
      (AnArc.La.mk (A := splitArc l) v.1 (ConjDual.toDual H v.2).toAddMonoidHom 0) := by
  letI := H.starRing
  let ζ : ℂˣ := Units.mk0 (zeta l.M) (Complex.exp_ne_zero _)
  have h : (ζ : ℂ) = algebraMap (FractionRing ℂ) ℂ (arcRoot c ℂ c.F.val.toRingHom (Nat.dvd_lcm_left l.M l.A)) :=
    IsScalarTower.algebraMap_apply ℂ (FractionRing ℂ) ℂ _
  have hζ : ζ ^ l.M = 1 := Units.ext ((Units.val_pow_eq_pow_val _ _).trans
    (isPrimitiveRoot_zeta (lt_of_lt_of_le three_pos l.three_le)).pow_eq_one)
  intro q hq
  obtain rfl := (qkExt_qkPt ℂ (isPrimitiveRoot_arcRoot c ℂ c.F.val.toRingHom (Nat.dvd_lcm_left l.M l.A)).pow_eq_one
    (algebraMap (FractionRing ℂ) ℂ) (RingHom.ext fun _ => rfl) hζ h v q).1 hq
  refine ⟨rfl, congrArg (pt _ ℂ) (MonoidHom.ext fun x => Units.ext ?_)⟩
  change ((ζ ^ ConjDual.toDual H v.2 x.toAdd : ℂˣ) : ℂ) =
    eTwoPi ((l.M : ℂ)⁻¹ * (0 + (ConjDual.toDual H v.2 x.toAdd : ℤ) - (splitArc l).H 0 0 / (2 * Complex.I)))
  rw [Units.val_zpow_eq_zpow_val, AnArc.H_zero_left, zero_div, sub_zero, zero_add, AnArc.e_mul_intCast]
  rfl
end GlobalTheory.GtAnModel
