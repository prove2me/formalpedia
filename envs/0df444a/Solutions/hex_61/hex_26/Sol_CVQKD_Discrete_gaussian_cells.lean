-- Prove2me | solution 1 for CVQKD.Discrete.gaussian_cells
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:34.245805+00:00
-- url     : https://prove2.me/submissions/d3fcd852-8765-4b6a-9b2a-84cc2402caf5

import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_98.hex_64.Thm_CVQKD_Discrete_word_cell
import Theorems.hex_fc.hex_11.Thm_CVQKD_Parallel_Reconciliation_announcementEve_positive
import Theorems.hex_a0.hex_98.Thm_CVQKD_Parallel_Reconciliation_gaussianCellMass_announce
import Theorems.hex_c6.hex_16.Thm_CVQKD_Parallel_Reconciliation_gaussianEveReference_integrable
import Theorems.hex_94.hex_22.Thm_CVQKD_Parallel_Reconciliation_gaussianEveReference_positive
import Theorems.hex_01.hex_f1.Thm_CVQKD_Parallel_Reconciliation_gaussianEve_announcement_cell
import Theorems.hex_36.hex_ed.Thm_CVQKD_Parallel_Reconciliation_softReference_trace

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]

theorem solution (hn : 4 ∣ n) (q : Quantization)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ i ∂μ, 0 < s i)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ i ∂μ, Positive (σ i)) (hσ1 : ∀ᵐ i ∂μ, realTrace (σ i) = 1)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x)) (A : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤
      A • operator (gaussianEveReference n s σ μ y)) :
    CellBound hn q f A := by
  refine ⟨softReference n hn q s σ μ, announcementEve_positive n
    (measurable_canonicalAnnounce n hn q) hs hs0 hσ hσ0 hσ1,
    (softReference_trace n hn q hs hs0 hσ hσ0 hσ1).le,?_⟩
  intro z c
  have hh := word_cell (cellWeight hn z c) (cell_measurable hn z c)
    (fun y => by unfold cellWeight; split <;> norm_num)
    (fun y => by unfold cellWeight; split <;> norm_num) hf hp
    (gaussianEveReference_integrable n hs hs0 hσ hσ0 hσ1)
    (gaussianEveReference_positive n hs hs0 hσ hσ0 hσ1) A hd
  have href : densityIntegral (selectedDensity (cellWeight hn z c)
      (gaussianEveReference n s σ μ)) volume = softReference n hn q s σ μ c := by
    have he : selectedDensity (cellWeight hn z c) (gaussianEveReference n s σ μ) =
        {y | announce n hn q z y = c}.indicator (gaussianEveReference n s σ μ) := by
      funext y
      by_cases hy : announce n hn q z y = c <;> simp [selectedDensity,cellWeight,hy]
    rw [he, gaussianEve_announcement_cell n (measurable_announce n hn q z)
      hs hs0 hσ hσ0 hσ1]
    apply densityIntegral_congr_ae
    exact Eventually.of_forall fun i => by simp only [gaussianCellMass_announce,referenceMass]
  rw [href] at hh
  exact hh
