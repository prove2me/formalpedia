-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_repr_cp_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:30:42.276874+00:00
-- url     : https://prove2.me/submissions/bf9d60f7-6a81-447a-91f5-c9a34f50707b

import Definitions.hex_b3.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeA
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Theorems.hex_3d.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cp_basis_of_mem
import Theorems.hex_2e.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cp_cm_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (x : Fin n × Fin n) (S T : Finset (Fin (n * n))) :
    star ((fockBasis n).repr (cpFock x.1 x.2 (fockBasis n S)) T) =
      (fockBasis n).repr (cpFock x.1 x.2 (fockBasis n S)) T := by
  by_cases hS : finProdFinEquiv x ∈ S
  · rw [lf_cp_basis_of_mem hS]
    simp
  · obtain ⟨τ, hτ, h1, -⟩ := lf_cp_cm_basis hS
    rw [h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs <;> rcases hτ with rfl | rfl <;> simp
end ReciprocityTheory.ChartRestriction.DS
