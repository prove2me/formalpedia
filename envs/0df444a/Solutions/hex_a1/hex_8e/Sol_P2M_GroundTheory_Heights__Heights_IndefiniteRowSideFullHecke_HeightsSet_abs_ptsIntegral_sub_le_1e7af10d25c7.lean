-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_abs_ptsIntegral_sub_le_1e7af10d25c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:18:24.66671+00:00
-- url     : https://prove2.me/submissions/b36f852d-83ab-4256-b347-d8802a02c2ae

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_4b.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveComplexPoint
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_57.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_SegreEqSmulOfEqvGen
import Theorems.hex_37.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_abs_fibreSum_sub_le_bc417eb0f03f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {e : ℕ}
omit [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
theorem _root_.solution (P : Ideal (MRing ι)) (φ : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ)
    (g g' : ((Σ k, ι k) → ℂ) → ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hP : 0 < degC P)
    (hg : ∀ z ∈ mcPts P, |g z - g' z| ≤ c) :
    |ptsIntegral P φ g - ptsIntegral P φ g'| ≤ c * degC P := by
  classical
  unfold ptsIntegral
  split_ifs with hΨ
  swap
  · simp only [sub_self, abs_zero]
    positivity
  unfold ptsIntegralAt
  rw [integral_unique, integral_unique]
  have hvol : (volume : Measure (Fin 0 → ℂ)).real Set.univ = 1 := by
    rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  rw [hvol, one_smul, one_smul]
  exact abs_fibreSum_sub_le P _ φ g g' hc0 hP hg _
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
