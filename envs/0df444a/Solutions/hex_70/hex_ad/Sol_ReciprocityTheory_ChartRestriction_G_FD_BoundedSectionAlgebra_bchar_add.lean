-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra.bchar_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:34.609327+00:00
-- url     : https://prove2.me/submissions/7f7f8f8b-2de7-4745-b2eb-68c10e98df45

import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_73.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TransvectionPeriodicity
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
open NumberField Complex MeasureTheory ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
theorem _root_.solution {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (la la' : Wt X.Ψ r) :
    bchar (la + la') b = bchar la b * bchar la' b := by
  unfold bchar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdet := (hb τ).1
  have htri : (mat b τ).BlockTriangular id := by
    intro a c h
    exact (hb τ).2 a c h
  rw [Matrix.det_of_upperTriangular htri] at hdet
  have hi : b τ i i ≠ 0 := (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)
  rw [Pi.add_apply, Pi.add_apply, zpow_add₀ hi]
end ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
