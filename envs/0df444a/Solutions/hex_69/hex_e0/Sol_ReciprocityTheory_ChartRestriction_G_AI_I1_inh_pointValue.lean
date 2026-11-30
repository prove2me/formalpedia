-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.inh_pointValue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:10:16.899127+00:00
-- url     : https://prove2.me/submissions/31aea275-4853-4fd7-b029-820ee60cb6fb

import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
import Theorems.hex_93.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_ptDeg
import Theorems.hex_6b.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_X_nmem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] [DecidableEq (Σ k, ι k)]
  {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {I : IFamily F ι} (hI : IsFieldIntersection I) (S : Finset (Σ k, ι k))
    (i : ∀ k, ι k) (hproj : IsProjVarF (inhV F S) 0)
    (hcov : ∀ s : Σ k, ι k, s ∉ S → s = ⟨s.1, i s.1⟩) (hdisj : ∀ k, (⟨k, i k⟩ : Σ k, ι k) ∉ S)
    (L : Fin 0 → K → ℤ) : I (inhV F S) 0 L = 1 := by
  rw [hI.1 _ L i hproj (fun k => inhV_X_nmem F S (hdisj k)), inh_ptDeg S i hcov hdisj]
  rfl
end ReciprocityTheory.ChartRestriction.G.AI.I1
