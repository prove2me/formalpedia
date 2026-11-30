-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.integ_iS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:36:33.961102+00:00
-- url     : https://prove2.me/submissions/b0bca6a6-7078-4fbf-9173-1e600e5c8d3f

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Theorems.hex_93.hex_8b.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_nm_fin
import Theorems.hex_7c.hex_b1.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_ae_mem_pi
import Theorems.hex_26.hex_bd.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_cont_iS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (μ : Measure V) [IsFiniteMeasureOnCompacts μ] (A : Fin (q + 1) → V →L[ℝ] V) {B : Set V} (hB : IsCompact B)
    (ω : V → V [⋀^Fin q]→L[ℝ] ℝ) (hω : ContinuousOn ω (KS A B))
    (w : (Fin (q + 1) → V) → Fin (q + 1) → V) (hw : Continuous w)
    (hwB : ∀ y ∈ Set.univ.pi (fun _ : Fin (q + 1) => B), w y ∈ Set.univ.pi fun _ => B) :
    Integrable (fun y => iS ω fun j => A j (w y j)) (Measure.pi fun _ : Fin (q + 1) => nm μ B) := by
  have hBt : μ B ≠ ⊤ := hB.measure_lt_top.ne
  haveI := nm_fin μ B hBt
  obtain ⟨hc, M, hM⟩ := cont_iS A hB ω hω
  have hs : MeasurableSet (Set.univ.pi fun _ : Fin (q + 1) => B) :=
    MeasurableSet.univ_pi fun _ => hB.isClosed.measurableSet
  have hae := ae_mem_pi μ hB.isClosed.measurableSet hBt q
  have hc' : ContinuousOn (fun y => iS ω fun j => A j (w y j)) (Set.univ.pi fun _ => B) :=
    hc.comp hw.continuousOn hwB
  refine Integrable.mono' (integrable_const M) ?_ ?_
  · have := hc'.aestronglyMeasurable (μ := Measure.pi fun _ : Fin (q + 1) => nm μ B) hs
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at this
  · filter_upwards [hae] with y hy
    simpa [Real.norm_eq_abs] using hM _ (hwB y hy)
end PositivityTheory.KB.LocalOverlapAverage.SimpM
