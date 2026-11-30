-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfMat_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:35:51.39395+00:00
-- url     : https://prove2.me/submissions/f5507f1c-c5fe-478a-a927-28af30ce221f

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_68.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_lfMatFull_eq_zero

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
theorem _root_.solution (ε : Fin n → Bool) (a b c d : Fin n) (T S : LfIdx ε) :
    (lfMat ε a b * lfMat ε c d) T S = (lfMatFull ε a b * lfMatFull ε c d) T.1 S.1 := by
  simp only [Matrix.mul_apply, lfMat, Matrix.submatrix_apply]
  have key : ∑ U : Finset (Fin (n * n)), lfMatFull ε a b T.1 U * lfMatFull ε c d U S.1 =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (n * n)) => U ⊆ lfPhysModes ε),
        lfMatFull ε a b T.1 U * lfMatFull ε c d U S.1 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro U _ hU
    have hU' : ¬ U ⊆ lfPhysModes ε := by simpa using hU
    rw [lfMatFull_eq_zero ε c d S.2 hU', mul_zero]
  rw [key, Finset.sum_subtype (p := fun U : Finset (Fin (n * n)) => U ⊆ lfPhysModes ε) _ (fun U => by simp)]
end ReciprocityTheory.ChartRestriction.DS
