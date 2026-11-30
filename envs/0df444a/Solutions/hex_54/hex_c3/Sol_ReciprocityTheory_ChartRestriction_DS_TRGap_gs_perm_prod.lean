-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gs_perm_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:36:43.948075+00:00
-- url     : https://prove2.me/submissions/c1966c09-b6ca-45c1-a113-dcc6584ad3a2

import Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {l1 l2 : List (Fin n × Fin n)} (h : l1.Perm l2) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ (l1.map fun x => ExteriorAlgebra.ι ℂ (Pi.single x (1 : ℂ))).prod =
      σ • (l2.map fun x => ExteriorAlgebra.ι ℂ (Pi.single x (1 : ℂ))).prod := by
  induction h with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | cons x _ ih =>
    obtain ⟨σ, hσ, e⟩ := ih
    exact ⟨σ, hσ, by simp only [List.map_cons, List.prod_cons, e, mul_smul_comm]⟩
  | swap x y l =>
    refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _), neg_mul, neg_one_smul]
  | trans _ _ ih1 ih2 =>
    obtain ⟨σ1, h1, e1⟩ := ih1
    obtain ⟨σ2, h2, e2⟩ := ih2
    refine ⟨σ1 * σ2, ?_, by rw [e1, e2, smul_smul]⟩
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num
end ReciprocityTheory.ChartRestriction.DS.TRGap
