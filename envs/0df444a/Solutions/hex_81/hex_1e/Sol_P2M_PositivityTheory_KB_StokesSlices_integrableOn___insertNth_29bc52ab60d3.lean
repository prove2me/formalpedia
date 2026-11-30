-- Prove2me | solution 1 for P2M_PositivityTheory_KB_StokesSlices_integrableOn___insertNth_29bc52ab60d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:34:02.19413+00:00
-- url     : https://prove2.me/submissions/b340c0b8-7203-4cc1-b04d-9adba4dc5a91

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Theorems.hex_02.hex_32.Thm_P2M_PositivityTheory_KB_StokesSlices_mem___insertNth_39d2ff36c3b3
import Theorems.hex_b6.hex_99.Thm_P2M_PositivityTheory_KB_StokesSlices_isCompact___d3d5cc6cd51b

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution {m : ℕ} (i : Fin (m + 1)) (G : (Fin (m + 1) → ℝ) → ℝ)
    (W : Set (Fin (m + 1) → ℝ)) (hΔW : Δ (m + 1) ⊆ W) (hG : ContinuousOn G W)
    (c : (Fin m → ℝ) → ℝ) (hc : Continuous c) (hc0 : ∀ s ∈ Δ m, 0 ≤ c s)
    (hc1 : ∀ s ∈ Δ m, c s ≤ 1 - ∑ j, s j) :
    IntegrableOn (fun s => G (i.insertNth (c s) s)) (Δ m) := by
  refine ContinuousOn.integrableOn_compact (isCompact_Δ m) ?_
  have hcont : Continuous (fun s : Fin m → ℝ => (i.insertNth (c s) s : Fin (m + 1) → ℝ)) :=
    Continuous.finInsertNth i hc continuous_id
  refine hG.comp hcont.continuousOn ?_
  intro s hs
  exact hΔW ((mem_Δ_insertNth i _ _).2 ⟨hs, hc0 s hs, hc1 s hs⟩)
end PositivityTheory.KB.StokesSlices
