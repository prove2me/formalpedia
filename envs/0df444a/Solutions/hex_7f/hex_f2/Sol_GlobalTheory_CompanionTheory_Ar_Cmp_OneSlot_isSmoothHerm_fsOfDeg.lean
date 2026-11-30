-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot.isSmoothHerm_fsOfDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:14:08.037994+00:00
-- url     : https://prove2.me/submissions/1366de5d-b05a-4dd4-9eae-399f1ec5160a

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
theorem _root_.solution (γ : K → ℕ) : IsSmoothHerm (fsOfDeg γ : HermLine ι) := by
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : (Σ k, ι k) → ℂ => ∏ k, blockNorm k z ^ γ k)
      {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by
    refine contDiffOn_prod fun k _ => ContDiffOn.pow ?_ _
    refine ContDiffOn.sqrt ?_ fun z hz => (sum_sq_pos (hz k)).ne'
    refine ContDiff.contDiffOn ?_
    refine ContDiff.sum fun i _ => ?_
    exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ _)
  exact h1.congr fun z hz =>
    show (blockSet ι).indicator (fun z : (Σ k, ι k) → ℂ => ∏ k, blockNorm k z ^ γ k) z = _ from
      indicator_of_mem (show z ∈ blockSet ι from hz) _
end GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
