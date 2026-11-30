-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_zpow_neg_mul_7bff5bf019f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:17.224128+00:00
-- url     : https://prove2.me/submissions/072f3cc5-fed4-4910-bfae-e4e55a5387c2

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (b : K → ℤ) :
    (∏ k, y ⟨k, c k⟩ ^ (-b k)) * ∏ k, y ⟨k, c k⟩ ^ (b k) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => by rw [← zpow_add₀ (hc k), neg_add_cancel, zpow_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
