-- Prove2me | solution 1 for ChainMapHierarchy.corollary_III_16
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:06:48.381914+00:00
-- url     : https://prove2.me/submissions/41b70dbb-6c02-4fbe-ad90-29e1d85fbdd7

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_45742ab2

theorem bd_eq0 (C D : F2Complex) (q p : C.ι × D.ι) :
    (chainMapComplex C D).bd q p =
      (if q.1 = p.1 then D.bd q.2 p.2 else 0) + (if q.2 = p.2 then C.bd q.1 p.1 else 0) := by
  show (∑ y, D.bd q.2 y * (if q.1 = p.1 ∧ y = p.2 then 1 else 0)) +
    (∑ x, (if x = p.1 ∧ q.2 = p.2 then 1 else 0) * C.bd q.1 x) = _
  congr 1
  · by_cases h : q.1 = p.1
    · simp [h]
    · simp [h]
  · by_cases h : q.2 = p.2
    · simp [h]
    · simp [h]

theorem bd_eq (C D : F2Complex) (q p : (chainMapComplex C D).ι) :
    (chainMapComplex C D).bd q p =
      (if q.1 = p.1 then D.bd q.2 p.2 else 0) + (if q.2 = p.2 then C.bd q.1 p.1 else 0) :=
  bd_eq0 C D q p

theorem isSparse_iff' (X : F2Complex) (w : ℕ) :
    X.IsSparse w ↔ (∀ x, (Finset.univ.filter fun y => X.bd x y ≠ 0).card ≤ w) ∧
      (∀ y, (Finset.univ.filter fun x => X.bd x y ≠ 0).card ≤ w) := by
  unfold IsSparse
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun x => by convert h1 x, fun y => by convert h2 y⟩

theorem sq_zero (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (r p : C.ι × D.ι) :
    ∑ q : C.ι × D.ι, ((if r.1 = q.1 then D.bd r.2 q.2 else 0) +
      (if r.2 = q.2 then C.bd r.1 q.1 else 0)) *
      ((if q.1 = p.1 then D.bd q.2 p.2 else 0) + (if q.2 = p.2 then C.bd q.1 p.1 else 0)) = 0 := by
  have hC0 : ∀ a b, ∑ x, C.bd a x * C.bd x b = 0 := fun a b => by
    have := congrFun (congrFun hC.2 a) b
    simpa [Matrix.mul_apply] using this
  have hD0 : ∀ a b, ∑ y, D.bd a y * D.bd y b = 0 := fun a b => by
    have := congrFun (congrFun hD.2 a) b
    simpa [Matrix.mul_apply] using this
  simp [Fintype.sum_prod_type, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
    Finset.sum_ite_eq, Finset.sum_ite_eq', hC0, hD0]
  rw [mul_comm (D.bd _ _), ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

theorem card_le_row (C D : F2Complex) (w : ℕ) (q : C.ι × D.ι)
    (hD : (Finset.univ.filter fun y => D.bd q.2 y ≠ 0).card ≤ w)
    (hC : (Finset.univ.filter fun x => C.bd q.1 x ≠ 0).card ≤ w) :
    (Finset.univ.filter fun p : C.ι × D.ι =>
      (if q.1 = p.1 then D.bd q.2 p.2 else 0) + (if q.2 = p.2 then C.bd q.1 p.1 else 0) ≠ 0).card
      ≤ 2 * w := by
  calc _ ≤ ((Finset.univ.filter fun y => D.bd q.2 y ≠ 0).image (fun y => (q.1, y)) ∪
        (Finset.univ.filter fun x => C.bd q.1 x ≠ 0).image (fun x => (x, q.2))).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases h1 : q.1 = p.1
        · by_cases h3 : D.bd q.2 p.2 = 0
          · right
            rw [if_pos h1, h3, zero_add] at hp
            by_cases h2 : q.2 = p.2
            · rw [if_pos h2] at hp
              exact ⟨p.1, hp, Prod.ext rfl h2⟩
            · rw [if_neg h2] at hp
              exact absurd rfl hp
          · left
            exact ⟨p.2, h3, Prod.ext h1 rfl⟩
        · rw [if_neg h1, zero_add] at hp
          right
          by_cases h2 : q.2 = p.2
          · rw [if_pos h2] at hp
            exact ⟨p.1, hp, Prod.ext rfl h2⟩
          · rw [if_neg h2] at hp
            exact absurd rfl hp
    _ ≤ ((Finset.univ.filter fun y => D.bd q.2 y ≠ 0).image (fun y => (q.1, y))).card +
        ((Finset.univ.filter fun x => C.bd q.1 x ≠ 0).image (fun x => (x, q.2))).card :=
        Finset.card_union_le _ _
    _ ≤ w + w := by
        gcongr
        · exact Finset.card_image_le.trans hD
        · exact Finset.card_image_le.trans hC
    _ = 2 * w := by ring

theorem card_le_col (C D : F2Complex) (w : ℕ) (p : C.ι × D.ι)
    (hD : (Finset.univ.filter fun y => D.bd y p.2 ≠ 0).card ≤ w)
    (hC : (Finset.univ.filter fun x => C.bd x p.1 ≠ 0).card ≤ w) :
    (Finset.univ.filter fun q : C.ι × D.ι =>
      (if q.1 = p.1 then D.bd q.2 p.2 else 0) + (if q.2 = p.2 then C.bd q.1 p.1 else 0) ≠ 0).card
      ≤ 2 * w := by
  calc _ ≤ ((Finset.univ.filter fun y => D.bd y p.2 ≠ 0).image (fun y => (p.1, y)) ∪
        (Finset.univ.filter fun x => C.bd x p.1 ≠ 0).image (fun x => (x, p.2))).card := by
        apply Finset.card_le_card
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases h1 : q.1 = p.1
        · by_cases h3 : D.bd q.2 p.2 = 0
          · right
            rw [if_pos h1, h3, zero_add] at hq
            by_cases h2 : q.2 = p.2
            · rw [if_pos h2] at hq
              exact ⟨q.1, hq, Prod.ext rfl h2.symm⟩
            · rw [if_neg h2] at hq
              exact absurd rfl hq
          · left
            exact ⟨q.2, h3, Prod.ext h1.symm rfl⟩
        · rw [if_neg h1, zero_add] at hq
          right
          by_cases h2 : q.2 = p.2
          · rw [if_pos h2] at hq
            exact ⟨q.1, hq, Prod.ext rfl h2.symm⟩
          · rw [if_neg h2] at hq
            exact absurd rfl hq
    _ ≤ ((Finset.univ.filter fun y => D.bd y p.2 ≠ 0).image (fun y => (p.1, y))).card +
        ((Finset.univ.filter fun x => C.bd x p.1 ≠ 0).image (fun x => (x, p.2))).card :=
        Finset.card_union_le _ _
    _ ≤ w + w := by
        gcongr
        · exact Finset.card_image_le.trans hD
        · exact Finset.card_image_le.trans hC
    _ = 2 * w := by ring

end P2M_45742ab2

open P2M_45742ab2 in
theorem solution (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex) :
    (chainMapComplex C D).IsChainComplex ∧
      ∀ w : ℕ, C.IsSparse w → D.IsSparse w → (chainMapComplex C D).IsSparse (2 * w) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q p hqp
    rw [bd_eq] at hqp
    show D.deg q.2 - -C.deg q.1 + 1 = D.deg p.2 - -C.deg p.1
    by_cases h1 : q.1 = p.1
    · by_cases h3 : D.bd q.2 p.2 = 0
      · rw [if_pos h1, h3, zero_add] at hqp
        by_cases h2 : q.2 = p.2
        · rw [if_pos h2] at hqp
          have := hC.1 _ _ hqp
          rw [h2]
          omega
        · rw [if_neg h2] at hqp
          exact absurd rfl hqp
      · have := hD.1 _ _ h3
        rw [h1]
        omega
    · rw [if_neg h1, zero_add] at hqp
      by_cases h2 : q.2 = p.2
      · rw [if_pos h2] at hqp
        have := hC.1 _ _ hqp
        rw [h2]
        omega
      · rw [if_neg h2] at hqp
        exact absurd rfl hqp
  · ext r p
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [bd_eq]
    exact sq_zero C D hC hD r p
  · intro w hCw hDw
    rw [isSparse_iff'] at hCw hDw ⊢
    constructor
    · intro q
      simp only [bd_eq]
      exact card_le_row C D w q (hDw.1 q.2) (hCw.1 q.1)
    · intro p
      simp only [bd_eq]
      exact card_le_col C D w p (hDw.2 p.2) (hCw.2 p.1)
