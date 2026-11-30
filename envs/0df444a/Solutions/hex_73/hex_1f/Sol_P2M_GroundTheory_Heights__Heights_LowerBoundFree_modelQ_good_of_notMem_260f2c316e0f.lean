-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_modelQ_good_of_notMem_260f2c316e0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:28.669851+00:00
-- url     : https://prove2.me/submissions/02b57cd9-d925-4b3e-b1de-a891c5652220

import Mathlib
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_b9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ModelProjObjects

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (E : Set M.Xc) : ∀ x ∉ modelBad M Ψ E, ∀ j, x ∈ (M.atlas.chart j).source →
      AnalyticAt ℂ (modelQ M Ψ ∘ (M.atlas.chart j).symm) (M.atlas.chart j x) ∧
        LinearMap.det (fderiv ℂ (modelQ M Ψ ∘ (M.atlas.chart j).symm) (M.atlas.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0 := by
  intro x hx j hj
  by_contra h
  exact hx (Or.inr (Or.inr ⟨j, hj, h⟩))
end GroundTheory.Heights₂.Heights.LowerBoundFree
