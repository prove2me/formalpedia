-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_cm_phys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:46:28.195696+00:00
-- url     : https://prove2.me/submissions/b191d37e-2ffa-4e2e-9289-09da77551042

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_c7.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_basis_of_mem
import Theorems.hex_97.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_basis_of_not_mem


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (i a : Fin n) {S : Finset (Fin (n * n))} (hS : S ⊆ lfPhysModes ε) :
    ∃ c : ℂ, ∃ U, U ⊆ lfPhysModes ε ∧ cmFock i a (fockBasis n S) = c • fockBasis n U := by
  by_cases hx : finProdFinEquiv (i, a) ∈ S
  · obtain ⟨σ, -, h1, -⟩ := lf_cm_basis_of_mem (x := (i, a)) hx
    exact ⟨σ, S.erase (finProdFinEquiv (i, a)), (Finset.erase_subset _ _).trans hS, h1⟩
  · exact ⟨0, S, hS, by rw [zero_smul]; exact lf_cm_basis_of_not_mem (x := (i, a)) hx⟩
end ReciprocityTheory.ChartRestriction.DS
