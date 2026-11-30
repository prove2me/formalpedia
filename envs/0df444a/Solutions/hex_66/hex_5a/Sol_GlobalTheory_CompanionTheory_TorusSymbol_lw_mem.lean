-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusSymbol.lw_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:01:08.040976+00:00
-- url     : https://prove2.me/submissions/c22537c1-3db2-4aae-9509-3cde04704a20

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_d3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BetaWeightOfTorusFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusSymbol
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.TorusSymbol
theorem _root_.solution (H : HolFacts) (μ : Fin n → ℤ) (w : List (Fin n × Fin n)) : lw w (PhiO μ) ∈ OmF n := by
  induction w with
  | nil => exact (H n μ).2.2.1
  | cons p w ih => exact (H n μ).1 _ _ ih
end GlobalTheory.CompanionTheory.TorusSymbol
