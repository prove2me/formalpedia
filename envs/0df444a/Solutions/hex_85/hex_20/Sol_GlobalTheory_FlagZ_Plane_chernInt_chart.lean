-- Prove2me | solution 1 for GlobalTheory.FlagZ.Plane.chernInt_chart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:10.432546+00:00
-- url     : https://prove2.me/submissions/83baa00a-2bed-498a-a3cc-4c6dd586454f

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Theorems.hex_d7.hex_d5.Thm_GlobalTheory_Weight_chernPart_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ArInt
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Plane
theorem solution {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ} {B : LB X}
    [SecondCountableTopology (CxPts p σ)] {φ : Weight p σ B} (h : φ.IsCInf) (c : AlgChart p σ D)
    (ht : c.e.target = Set.univ) {ρ : ReciprocityTheory.L2DbarEstimates.V D → ℝ} (hρ : Continuous ρ) (h0 : ∀ v, 0 ≤ ρ v)
    (hc : ∀ v, c.chernDens φ (c.e.symm v) = ρ v) (f : CxPts p σ → ℝ) :
    φ.chernInt D c.e.source f = ∫ v, ρ v * f (c.e.symm v) := by
  have hm := (c.e.symm.isOpenEmbedding ht).measurableEmbedding
  have key (ε : ℤˣ) : (φ.chernPart D ε).restrict c.e.source =
      (volume.withDensity fun v => ENNReal.ofReal ((ε : ℤ) * ρ v)).map c.e.symm := by
    ext T hT
    rw [Measure.restrict_apply hT, Weight.chernPart_apply h ε c (hT.inter c.e.open_source.measurableSet)
      Set.inter_subset_right, hm.map_apply, withDensity_apply _ (hm.measurable hT), Set.inter_comm,
      c.e.image_source_inter_eq', ht, Set.univ_inter]
    simp only [hc]
  have hi (ε : ℤˣ) : ∫ y in c.e.source, f y ∂φ.chernPart D ε =
      ∫ v, (ENNReal.ofReal ((ε : ℤ) * ρ v)).toReal • f (c.e.symm v) := by
    rw [key, hm.integral_map, integral_withDensity_eq_integral_toReal_smul
      (hρ.measurable.const_mul _).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [Weight.chernInt, hi, hi]
  simp [ENNReal.ofReal_of_nonpos (neg_nonpos.2 (h0 _)), ENNReal.toReal_ofReal (h0 _)]
