-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKeyTransfer.eword_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:40.281094+00:00
-- url     : https://prove2.me/submissions/f0484773-2c91-4c76-b633-25b428ec4893

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
import Theorems.hex_ab.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_ecV_local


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
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace GlobalTheory.CompanionTheory.RgKeyTransfer
theorem _root_.solution (ε : Fin n → Bool) {F f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    {U W : Set (Matrix (Fin n) (Fin n) ℂ)} {m : Matrix (Fin n) (Fin n) ℂ} (hU : IsOpen U) (hW : IsOpen W)
    (hdiff : ∀ D, DifferentiableOn ℂ (lWord D F) U) (hWU : ∀ g ∈ W, g⁻¹ * m ∈ U)
    (hf : ∀ g ∈ W, inUJ ε g → f g = F (g⁻¹ * m)) (L : List (Fin n × Fin n)) :
    ∀ g ∈ W, inUJ ε g → Formalism.REAL.Eword ε L f g =
      lWord ((L.map fun p => Matrix.single p.1 p.2 (1 : ℂ)).map Neg.neg) F (g⁻¹ * m) := by
  induction L with
  | nil => exact hf
  | cons p L ih =>
    intro g hg hgu
    exact ta_ecV_local ε hW hg hgu ((hdiff _).differentiableAt (hU.mem_nhds (hWU g hg))) ih
      (Matrix.single p.1 p.2 (1 : ℂ))
end GlobalTheory.CompanionTheory.RgKeyTransfer
