-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LPR.diagonal_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:48:57.771369+00:00
-- url     : https://prove2.me/submissions/94388a83-077a-4ddf-9684-ba7b63b01137

import Definitions.hex_6f.hex_64.Def_Formalism_PieriBlockIdeals_StatementLPR
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Theorems.hex_71.hex_4a.Thm_Formalism_CohomologicalDescent_LPR_lpr_inv
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
namespace Formalism.CohomologicalDescent.LPR
theorem _root_.solution : DiagTransfer := by
  classical
  intro K M A _ _ _ _ _ i g f hi hgf hf
  rw [eq_top_iff]
  intro x _
  have hx : i x ∈ ⨆ μ : K, Module.End.eigenspace f μ := by
    rw [hf]
    exact Submodule.mem_top
  obtain ⟨c, hcmem, hcsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  have heig : ∀ μ ∈ c.support, f (c μ) = μ • c μ := fun μ _ => Module.End.mem_eigenspace_iff.mp (hcmem μ)
  have hsum : ∑ μ ∈ c.support, c μ ∈ LinearMap.range i := ⟨x, hcsum.symm⟩
  have hp : ∀ y ∈ LinearMap.range i, f y ∈ LinearMap.range i := by
    rintro _ ⟨z, rfl⟩
    exact ⟨g z, hgf z⟩

  have hin := lpr_inv f (LinearMap.range i) hp c.support c heig hsum
  choose w hw using fun μ : {μ // μ ∈ c.support} => LinearMap.mem_range.mp (hin μ.1 μ.2)
  let W : K → M := fun μ => if h : μ ∈ c.support then w ⟨μ, h⟩ else 0
  have hW : ∀ μ ∈ c.support, i (W μ) = c μ := fun μ h => by
    simp only [W, dif_pos h]
    exact hw ⟨μ, h⟩
  have hxsum : x = ∑ μ ∈ c.support, W μ := by
    apply hi
    rw [map_sum, Finset.sum_congr rfl hW]
    exact hcsum.symm
  rw [hxsum]
  refine Submodule.sum_mem _ fun μ hμ => (le_iSup (fun μ => Module.End.eigenspace g μ) μ) ?_
  rw [Module.End.mem_eigenspace_iff]
  apply hi
  rw [hgf, hW μ hμ, heig μ hμ, map_smul, hW μ hμ]
end Formalism.CohomologicalDescent.LPR
