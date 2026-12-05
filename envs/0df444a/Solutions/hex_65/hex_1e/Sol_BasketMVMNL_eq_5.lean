-- Prove2me | solution 1 for BasketMVMNL.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:33:58.924701+00:00
-- url     : https://prove2.me/submissions/8cab8366-3f47-44bc-9fbf-d604191f5eab

import Mathlib
import Definitions.hex_70.hex_e1.Def_BasketMVMNL_Model
import Definitions.hex_18.hex_1c.Def_BasketMVMNL_Rounding

open BasketMVMNL Finset

/-- Weight of a group's choice: `1` for no purchase, `vᵢ,ⱼ xᵢ,ⱼ` for product `i`. -/
noncomputable def bm1W {J I : ℕ} (P : Instance J I) (x : Assortment J I) (j : Fin J) :
    Option (Fin I) → ℝ
  | none => 1
  | some i => P.v j i * bit (x j i)

/-- Weight of a group's choice without the offer indicator. -/
noncomputable def bm1U {J I : ℕ} (P : Instance J I) (j : Fin J) : Option (Fin I) → ℝ
  | none => 1
  | some i => P.v j i

lemma bm1_exp_mu {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (y : Bundle J I) (hy : y ≠ emptyBundle J I) :
    Real.exp (mu P y) = ∏ j, bm1U P j (y j) := by
  have hint : (∑ j, ∑ i, ∑ j', ∑ i',
      if j < j' ∧ y j = some i ∧ y j' = some i' then P.ψ j i j' i' else (0 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i' _ => ?_
    split_ifs with h
    · exact hψ j i j' i' (ne_of_lt h.1)
    · rfl
  rw [mu, if_neg hy, hint, add_zero, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases h : y j with
  | none => simp [bm1U]
  | some k =>
    simp only [Option.some.injEq, bm1U]
    rw [Finset.sum_ite_eq]
    simp [Real.exp_log (hP.v_pos j k)]

lemma bm1_key {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) (y : Bundle J I) :
    (if Permissible x y then Real.exp (mu P y) else 0) =
      ∏ j, bm1W P x j (y j) + if y = emptyBundle J I then P.v0 - 1 else 0 := by
  by_cases he : y = emptyBundle J I
  · subst he
    have hperm : Permissible x (emptyBundle J I) := by
      intro j i h; simp [emptyBundle] at h
    rw [if_pos hperm, if_pos rfl, mu, if_pos rfl, Real.exp_log (by linarith [hP.one_lt_v0])]
    simp [emptyBundle, bm1W]
  · rw [if_neg he, add_zero]
    by_cases hp : Permissible x y
    · rw [if_pos hp, bm1_exp_mu P hP hψ y he]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases h : y j with
      | none => simp [bm1U, bm1W]
      | some k => simp [bm1U, bm1W, bit, hp j k h]
    · rw [if_neg hp]
      simp only [Permissible, not_forall] at hp
      obtain ⟨j, i, hji, hx⟩ := hp
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hji, bm1W, bit, hx]

lemma bm1_sumW {J I : ℕ} (P : Instance J I) (x : Assortment J I) (j : Fin J) :
    ∑ o, bm1W P x j o = γ P x j := by
  rw [Fintype.sum_option]; simp [bm1W, γ]

lemma bm1_denom {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) :
    ∑ y ∈ bundles x, Real.exp (mu P y) = P.v0 - 1 + Γ P x := by
  rw [bundles, Finset.sum_filter]
  simp_rw [bm1_key P hP hψ x]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (emptyBundle J I),
    if_pos (Finset.mem_univ _), Γ]
  simp_rw [← bm1_sumW P x]
  rw [Fintype.prod_sum]
  ring

lemma bm1_numer {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) (j : Fin J) (i : Fin I) :
    ∑ y ∈ (bundles x).filter (fun y => y j = some i), Real.exp (mu P y) =
      P.v j i * bit (x j i) * ∏ j' ∈ Finset.univ.erase j, γ P x j' := by
  classical
  let W : Fin J → Option (Fin I) → ℝ := fun j' o =>
    if j' = j then (if o = some i then bm1W P x j' o else 0) else bm1W P x j' o
  have hpt : ∀ y : Bundle J I,
      (if y j = some i then (if Permissible x y then Real.exp (mu P y) else 0) else 0) =
        ∏ j', W j' (y j') := by
    intro y
    rw [bm1_key P hP hψ x]
    by_cases hy : y j = some i
    · have hne : y ≠ emptyBundle J I := by
        intro h; rw [h] at hy; simp [emptyBundle] at hy
      rw [if_pos hy, if_neg hne, add_zero]
      refine Finset.prod_congr rfl fun j' _ => ?_
      by_cases hj : j' = j
      · subst hj; simp [W, hy]
      · simp [W, hj]
    · rw [if_neg hy]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [W, hy]
  rw [bundles, Finset.filter_filter, Finset.sum_filter]
  have : ∀ y : Bundle J I,
      (if Permissible x y ∧ y j = some i then Real.exp (mu P y) else 0) =
        (if y j = some i then (if Permissible x y then Real.exp (mu P y) else 0) else 0) := by
    intro y; by_cases h1 : Permissible x y <;> by_cases h2 : y j = some i <;> simp [h1, h2]
  simp_rw [this, hpt]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · rw [Fintype.sum_option]; simp [W, bm1W]
  · refine Finset.prod_congr rfl fun j' hj' => ?_
    rw [Finset.mem_erase] at hj'
    simp only [W, if_neg hj'.1]
    exact bm1_sumW P x j'

lemma bm5_Pij {J I : ℕ} (P : Instance J I) (x : Assortment J I) (j : Fin J) (i : Fin I) :
    Pij P x j i = (∑ y ∈ (bundles x).filter (fun y => y j = some i), Real.exp (mu P y)) /
      ∑ y ∈ bundles x, Real.exp (mu P y) := by
  rw [Pij, Finset.sum_div]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_filter, bundles, Finset.mem_filter] at hy
  rw [prob, if_pos hy.1.2]

lemma bm1_lemma_1 {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) (j : Fin J) (i : Fin I) :
    Pij P x j i =
      P.v j i * bit (x j i) * (∏ j' ∈ Finset.univ.erase j, γ P x j') / (P.v0 - 1 + Γ P x) := by
  rw [bm5_Pij, bm1_numer P hP hψ x j i, bm1_denom P hP hψ x]

lemma bm5_rev {J I : ℕ} (P : Instance J I) (x : Assortment J I) :
    ∑ y ∈ bundles x, bundleRev P y * Real.exp (mu P y) =
      ∑ j, ∑ i, P.r j i *
        ∑ y ∈ (bundles x).filter (fun y => y j = some i), Real.exp (mu P y) := by
  simp_rw [bundleRev, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem solution {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (x : Assortment J I) :
    R P x = ∑ j, ∑ i, P.r j i * Pij P x j i ∧
    R P x = (∑ j, ∑ i, P.r j i * P.v j i * bit (x j i) * ∏ j' ∈ Finset.univ.erase j, γ P x j') /
      (P.v0 - 1 + Γ P x) := by
  have h1 : R P x = ∑ j, ∑ i, P.r j i * Pij P x j i := by
    rw [R, bm5_rev, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bm5_Pij, mul_div_assoc]
  refine ⟨h1, ?_⟩
  rw [h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bm1_lemma_1 P hP hψ x j i]
  ring
