-- Prove2me | solution 1 for NUS.abs_det_le_prod_col_l1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:40:20.764297+00:00
-- url     : https://prove2.me/submissions/7f2d502e-376d-46eb-8c37-f4061a187690

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) :
    |A.det| ≤ ∏ c, ∑ r, |A r c| := by
  classical
  rw [Matrix.det_apply]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have habs : ∀ σ : Equiv.Perm (Fin N),
      |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = ∏ i, |A (σ i) i| := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Units.smul_def, Finset.abs_prod]
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin N) => (⇑σ : Fin N → Fin N)) :=
    fun σ τ h => Equiv.coe_fn_injective h
  calc ∑ σ : Equiv.Perm (Fin N), |Equiv.Perm.sign σ • ∏ i, A (σ i) i|
      = ∑ σ : Equiv.Perm (Fin N), ∏ i, |A (σ i) i| :=
        Finset.sum_congr rfl fun σ _ => habs σ
    _ = ∑ f ∈ Finset.univ.map ⟨_, hinj⟩, ∏ i, |A (f i) i| :=
        (Finset.sum_map Finset.univ ⟨_, hinj⟩ (fun g => ∏ i, |A (g i) i|)).symm
    _ ≤ ∑ f : Fin N → Fin N, ∏ i, |A (f i) i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun f _ _ => Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ = ∏ i, ∑ r, |A r i| := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end NUS
