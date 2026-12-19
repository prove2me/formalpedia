-- Prove2me | solution 1 for ChoresWMMS.wmms_item_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:48:06.666563+00:00
-- url     : https://prove2.me/submissions/d4331d61-2517-416a-be5c-3b5da98f19d9

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : ChoresWMMS.Instance N M)
    (I' : ChoresWMMS.Instance N M') (f : M → M') (hf : Function.Injective f)
    (hw : I'.w = I.w) (hpos : ∀ j, 0 < I.w j) (i : N) (hv : ∀ e, I.v i e ≤ I'.v i (f e))
    (hnn : ∀ e', 0 ≤ I'.v i e') :
    WMMS I i ≤ WMMS I' i := by
  have hcost : ∀ (A' : M' → N) (j : N), I.cost i (bundle (A' ∘ f) j) ≤ I'.cost i (bundle A' j) := by
    intro A' j
    unfold Instance.cost
    calc ∑ e ∈ bundle (A' ∘ f) j, I.v i e ≤ ∑ e ∈ bundle (A' ∘ f) j, I'.v i (f e) :=
          Finset.sum_le_sum (fun e _ => hv e)
      _ = ∑ e' ∈ (bundle (A' ∘ f) j).map ⟨f, hf⟩, I'.v i e' := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ e' ∈ bundle A' j, I'.v i e' := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e' he'
            simp only [Finset.mem_map, bundle, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Function.comp] at he' ⊢
            obtain ⟨e, he, rfl⟩ := he'
            exact he
          · intro e' _ _; exact hnn e'
  have hU : ∀ A' : M' → N, unfairness I i (A' ∘ f) ≤ unfairness I' i A' := by
    intro A'; unfold unfairness
    apply Finset.sup'_le; intro j _
    refine le_trans ?_ (Finset.le_sup' (fun j => I'.cost i (bundle A' j) / I'.w j) (mem_univ j))
    simp only [hw]
    exact div_le_div_of_nonneg_right (hcost A' j) (hpos j).le
  unfold WMMS
  rw [hw]
  refine mul_le_mul_of_nonneg_left ?_ (hpos i).le
  apply Finset.le_inf'; intro A' _
  exact le_trans (Finset.inf'_le _ (mem_univ _)) (hU A')
