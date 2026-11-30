-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lagrange_on_eigenTensorSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:02:49.368496+00:00
-- url     : https://prove2.me/submissions/30dfa729-4a64-4a26-984b-8f417517f3be

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Theorems.hex_1a.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_eigenTensorSpace_gen_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (θ : Fin n → ℝ) (s : Fin n) {x : Fin n → M}
    (hx : x ∈ Xs (eeV E) (genSub E V) (θ s)) :
    aeval (eeV E) (k3bP θ s) x = (k3bP θ s).eval ((θ s : ℝ) : ℂ) • x :=
  Module.End.aeval_apply_of_mem_apply_eq_smul (mem_eigenTensorSpace_gen_iff.1 hx).2
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
