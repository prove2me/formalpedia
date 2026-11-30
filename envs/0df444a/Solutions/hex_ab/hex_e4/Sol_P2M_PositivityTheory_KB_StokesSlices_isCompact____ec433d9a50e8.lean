-- Prove2me | solution 1 for P2M_PositivityTheory_KB_StokesSlices_isCompact____ec433d9a50e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:15:27.423189+00:00
-- url     : https://prove2.me/submissions/1f17e69f-5569-439a-ba68-5b4f6b057554

import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_PInsertNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution (m : ℕ) : IsCompact (Δ m) := by
  have hsub : Δ m ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro t ht i _
    refine ⟨ht.1 i, ?_⟩
    calc t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
      _ ≤ 1 := ht.2
  have hcl : IsClosed (Δ m) := by
    have h1 : IsClosed {t : Fin m → ℝ | ∀ j, 0 ≤ t j} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {t : Fin m → ℝ | ∑ j, t j ≤ 1} :=
      isClosed_le (continuous_finset_sum _ fun j _ => continuous_apply j) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
end PositivityTheory.KB.StokesSlices
