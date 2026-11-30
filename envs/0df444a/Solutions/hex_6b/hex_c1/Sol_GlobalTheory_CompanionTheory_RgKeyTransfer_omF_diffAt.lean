-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKeyTransfer.omF_diffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:01:26.47815+00:00
-- url     : https://prove2.me/submissions/672e99cd-1356-4cc5-83d4-b2dde8c67dd1

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
import Theorems.hex_d6.hex_24.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_isOpen_omegaSet
import Theorems.hex_29.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_PsW_diffAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgKeyTransfer
theorem _root_.solution {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : F ∈ OmF n) {z : Matrix (Fin n) (Fin n) ℂ}
    (hz : z ∈ OmegaSet n) : DifferentiableAt ℂ F z :=
  PsW.diffAt hF.1 isOpen_omegaSet hz
end GlobalTheory.CompanionTheory.RgKeyTransfer
