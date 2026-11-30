-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKeyTransfer.contDiffOn_vector_field_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:36.16715+00:00
-- url     : https://prove2.me/submissions/7a7915a3-485c-496b-8e4e-3dc510ffd44c

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
import Theorems.hex_73.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_PsW_contDiff_mmul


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
theorem _root_.solution (Y : Fin n → Fin n → ℂ) (F : (Fin n → Fin n → ℂ) → ℂ) (S : Set (Fin n → Fin n → ℂ))
    (hS : IsOpen S) (hF : ContDiffOn ℂ ⊤ F S) :
    ContDiffOn ℂ ⊤ (fun z => -(fderiv ℂ F z (PsW.mmul Y z))) S := by
  have h1 : ContDiffOn ℂ ⊤ (fderiv ℂ F) S := hF.fderiv_of_isOpen hS le_top
  have h2 : ContDiff ℂ ⊤ fun z : Fin n → Fin n → ℂ => PsW.mmul Y z :=
    PsW.contDiff_mmul contDiff_const contDiff_id
  exact (h1.clm_apply h2.contDiffOn).neg
end GlobalTheory.CompanionTheory.RgKeyTransfer
