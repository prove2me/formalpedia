-- Prove2me | solution 1 for LipStableCA.observation_4_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:57.501607+00:00
-- url     : https://prove2.me/submissions/b47ae6d7-ad24-44f3-a434-b11a4ed392fd

import Definitions.hex_32.hex_42.Def_LipStableCA_randomDiscount

open LipStableCA

private lemma le_firstMaximizerOn {α : Type*} (ord : LinearOrder α) (s : Finset α)
    (hs : s.Nonempty) (f : α → ℝ) (x : α) (hx : x ∈ s) :
    f x ≤ f (firstMaximizerOn ord s hs f) := by
  classical
  have hm : firstMaximizerOn ord s hs f ∈ s.filter (fun a => ∀ b ∈ s, f b ≤ f a) := by
    unfold firstMaximizerOn
    exact @Finset.min'_mem α ord _ _
  exact (Finset.mem_filter.mp hm).2 x hx

theorem solution {n m : ℕ} (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1)
    (U : Fin n → Finset (Fin m) → ℝ) (hU : ∀ h C, U h C ∈ Set.Icc (0 : ℝ) 1) (v : Profile n m)
    (hv : IsProfile v) (i : Fin n) :
    0 ≤ expectedPayment ord (discount ϵ U) v i ∧
      expectedPayment ord (discount ϵ U) v i ≤
        discount ϵ U i ((selected ord (discount ϵ U) v).1 i) *
          v i ((selected ord (discount ϵ U) v).1 i) := by
  let a := discount ϵ U
  let S := selected ord a v
  have hterm (B : Finset (Fin m)) : 0 ≤ a i B * v i B := by
    apply mul_nonneg
    · unfold a discount
      split
      · exact zero_le_one
      · apply sub_nonneg.mpr
        exact (mul_le_of_le_one_right h0.le
          (Real.rpow_le_one (hU i B).1 (hU i B).2 (by positivity))).trans h1.le
    · exact (hv i).1.ge.trans ((hv i).2 ∅ B (Finset.empty_subset B))
  have hsum (T : Alloc n m) :
      othersDiscounted a v i T + a i (T.1 i) * v i (T.1 i) = discountedWelfare a v T :=
    Finset.sum_erase_add Finset.univ (fun h => a h (T.1 h) * v h (T.1 h)) (Finset.mem_univ i)
  unfold expectedPayment
  constructor
  · exact sub_nonneg.mpr (Finset.le_sup' (othersDiscounted a v i) (Finset.mem_univ S))
  · apply sub_le_iff_le_add'.mpr
    apply Finset.sup'_le
    intro T hT
    calc
      othersDiscounted a v i T ≤ discountedWelfare a v T := by
        rw [← hsum T]
        exact le_add_of_nonneg_right (hterm _)
      _ ≤ discountedWelfare a v S :=
        le_firstMaximizerOn ord Finset.univ Finset.univ_nonempty (discountedWelfare a v) T hT
      _ = _ := (hsum S).symm
