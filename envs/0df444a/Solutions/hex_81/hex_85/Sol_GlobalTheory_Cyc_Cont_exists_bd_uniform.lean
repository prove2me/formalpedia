-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.exists_bd_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:08:52.373993+00:00
-- url     : https://prove2.me/submissions/d8e0801f-c686-49f7-b3b2-5c9dbdb0f3c2

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Theorems.hex_a4.hex_aa.Thm_GlobalTheory_Cyc_Cont_Bd_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution {ι : Type} [Finite ι] {r : ℝ} (f : ι → K⟦X⟧) (h : ∀ i, ∃ c, Bd r c (f i)) :
    ∃ c, 0 ≤ c ∧ ∀ i, Bd r c (f i) := by
  choose c hc using h
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun i => (hc i).mono ((hB ⟨i, rfl⟩).trans (le_max_left _ _))⟩
end GlobalTheory.Cyc.Cont
