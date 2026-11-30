-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieFrame.exists_unitAt_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:13:29.459016+00:00
-- url     : https://prove2.me/submissions/9770234a-bd73-42a3-9c19-d4b8effd1f6d

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Theorems.hex_b2.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_isUnit_iff_unitAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.TieFrame
theorem _root_.solution (hg : IsCptGen ξ) (p : Cpt ξ) {k : ℕ} (f c : Fin k → Ω)
    (hf : ∀ l, f l ∈ regAt ξ p) (hc : ∀ l, c l ∈ regAt ξ p) (h1 : ∑ l, c l * f l = 1) :
    ∃ l, unitAt ξ p (f l) := by
  choose f' hf' using hf
  choose c' hc' using hc
  have hs : ∑ l, c' l * f' l = 1 := (hg.inj p) (by simp [map_sum, hf', hc', h1])
  by_contra hno
  have hmem : ∀ l, c' l * f' l ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk p.1) := fun l => by
    refine Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu => hno ⟨l, ?_⟩)
    have := (isUnit_iff_unitAt (hg.inj p) (f' l)).1 hu
    rwa [hf'] at this
  have := Ideal.sum_mem _ fun l (_ : l ∈ Finset.univ) => hmem l
  rw [hs] at this
  exact (Ideal.ne_top_iff_one _).1 (Ideal.IsPrime.ne_top inferInstance) this
end GlobalTheory.CompanionTheory.Ar.TieFrame
