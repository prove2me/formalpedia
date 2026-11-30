-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HolOm.contDiffOn_PhiM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:05:01.417503+00:00
-- url     : https://prove2.me/submissions/b4b20542-8f4d-48a9-8e46-626176d0d7e3

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
import Theorems.hex_91.hex_e1.Thm_GlobalTheory_CompanionTheory_HolOm_contDiffAt_lead_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolOm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.RgDs.K
namespace GlobalTheory.CompanionTheory.HolOm
theorem _root_.solution (μ : Fin n → ℤ) : ContDiffOn ℂ ⊤ (PhiM μ) (OmegaSet n) := by
  intro z hz
  have h : ContDiffAt ℂ ⊤ (PhiM μ) z := by
    have : PhiM μ = fun z => ∏ i : Fin n, lead ((i : ℕ) + 1) z ^ (-(μ i - muNext μ i)) := rfl
    rw [this]
    refine contDiffAt_prod fun i _ => ?_
    exact contDiffAt_lead_zpow _ _ (hz i)
  exact h.contDiffWithinAt
end GlobalTheory.CompanionTheory.HolOm
