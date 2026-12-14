-- Prove2me | solution 1 for ProductFraming.Trunc.theorem_2_type_dependent
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:27.477833+00:00
-- url     : https://prove2.me/submissions/128922d3-bd88-40e2-85e5-5b79dc3b58ef

import Mathlib
import Definitions.hex_02.hex_74.Def_ProductFraming_Trunc_Framing
import Definitions.hex_56.hex_a4.Def_ProductFraming_Trunc_Model

open Finset ProductFraming.Trunc ProductFraming.Nest

private theorem consideration_card_le {n m p x : ℕ} {f : Fin n → ℕ}
    (hf : Feasible m p f) (hx : x ≤ m) : (consideration f x).card ≤ x * p := by
  let page (j : ℕ) := univ.filter (fun i => f i = j)
  calc
    (consideration f x).card ≤ ((Icc 1 x).biUnion page).card := by
      apply card_le_card
      intro i hi
      exact mem_biUnion.mpr ⟨f i, mem_Icc.mpr (mem_filter.mp hi).2,
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    _ ≤ ∑ j ∈ Icc 1 x, (page j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ Icc 1 x, p := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj₁, hjx⟩ := mem_Icc.mp hj
      exact hf.2 j (mem_Icc.mpr ⟨hj₁, hjx.trans hx⟩)
    _ = x * p := by simp

theorem solution {n : ℕ} (m p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (r : Fin n → ℝ) (Pt : ℕ → Fin n → Finset (Fin n) → ℝ)
    (hP : ∀ x ∈ Icc 1 m, ProductFraming.Nest.IsChoiceModel (Pt x)) (lam : ℕ → ℝ) (hlam : ProductFraming.Nest.IsPageLaw m lam) :
    VoptT m p lam r Pt ≤ ∑ x ∈ Icc 1 m, lam x * Ut p r Pt x := by
  classical
  unfold VoptT
  apply Finset.sup'_le
  intro g hg
  have hf : Feasible m p (fun i => (g i : ℕ)) := (mem_filter.mp hg).2
  unfold Vt
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hlam.1 x hx)
  unfold Ut
  exact Finset.le_sup' (Rt r Pt x)
    (mem_filter.mpr ⟨mem_univ _, consideration_card_le hf (mem_Icc.mp hx).2⟩)
