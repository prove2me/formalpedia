-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot.mInt_congr_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:19:00.560311+00:00
-- url     : https://prove2.me/submissions/5623f153-61e0-4858-a83f-599b9ed8561b

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioSameDivisorMultiplicitiesStatement
import Definitions.hex_ec.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
open MvPolynomial MeasureTheory Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Φ : Fin e → LocPot X) {g g' : X → ℝ}
    (h : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' {x | g x ≠ g' x}) = 0) :
    mInt A Φ g = mInt A Φ g' := by
  unfold mInt
  split_ifs with hP
  · unfold integralWith
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    refine (ae_restrict_iff' (A.chart j).open_target.measurableSet).mpr ?_
    refine ae_iff.mpr (measure_mono_null (fun y hy => ?_) (h j))
    simp only [mem_setOf_eq, Classical.not_imp] at hy
    refine ⟨hy.1, fun he => hy.2 ?_⟩
    have he' : g ((A.chart j).symm y) = g' ((A.chart j).symm y) := he
    rw [he']
  · rfl
end GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
