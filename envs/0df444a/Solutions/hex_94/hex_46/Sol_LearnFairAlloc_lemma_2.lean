-- Prove2me | solution 1 for LearnFairAlloc.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:34:22.960262+00:00
-- url     : https://prove2.me/submissions/6ff9d713-19a7-489d-a66c-f9bf9a238da8

import Mathlib
import Definitions.hex_9a.hex_90.Def_LearnFairAlloc_Knife

namespace LearnFairAlloc
namespace L2Aux

theorem ext_family (n m : ℕ) (d : Fin (n - 1) → ℕ) (t : Fin n) (j : ℕ) :
    knifeExt n m (knifeFamily n m d t) j =
      knifeExt n m d j + (if j ≠ 0 ∧ j - 1 < n - 1 ∧ j - 1 < t.val then 1 else 0) := by
  unfold knifeExt knifeFamily
  by_cases h0 : j = 0
  · simp [h0]
  · by_cases h1 : j - 1 < n - 1
    · simp [h0, h1]
    · simp [h0, h1]

theorem ext_mono (n m : ℕ) (d : Fin (n - 1) → ℕ) (hd : IsValidKnifePos n m d) {i j : ℕ}
    (hij : i ≤ j) : knifeExt n m d i ≤ knifeExt n m d j := by
  obtain ⟨hb, hmono⟩ := hd
  unfold knifeExt
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · simp [hj0]
    · by_cases hj1 : j - 1 < n - 1
      · simp only [hj0, hj1, dif_pos, if_false, if_true]
        have := hb ⟨j - 1, hj1⟩; simp; omega
      · simp [hj0, hj1]
  · have hj0 : j ≠ 0 := by omega
    by_cases hi1 : i - 1 < n - 1
    · by_cases hj1 : j - 1 < n - 1
      · simp only [hi0, hj0, hi1, hj1, dif_pos, if_false]
        exact hmono (Fin.mk_le_mk.2 (by omega))
      · simp only [hi0, hj0, hi1, hj1, dif_pos, dif_neg, if_false, not_false_eq_true]
        exact (hb ⟨i - 1, hi1⟩).2
    · have hj1 : ¬ j - 1 < n - 1 := by omega
      simp [hi0, hj0, hi1, hj1]

theorem disj (n m : ℕ) (d : Fin (n - 1) → ℕ) (hd : IsValidKnifePos n m d) (t b b' : Fin n)
    (hbb : b' ≠ b) (x : Fin m) (h1 : x ∈ partBundle n m (knifeFamily n m d t) b')
    (h2 : x ∈ partBundle n m (knifeFamily n m d t) b) : False := by
  simp only [partBundle, Finset.mem_filter, Finset.mem_univ, true_and, ext_family] at h1 h2
  have hne : b'.val ≠ b.val := fun h => hbb (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hm := ext_mono n m d hd (i := b'.val + 1) (j := b.val) (by omega)
    split_ifs at h1 h2 <;> omega
  · have hm := ext_mono n m d hd (i := b.val + 1) (j := b'.val) (by omega)
    split_ifs at h1 h2 <;> omega

end L2Aux
end LearnFairAlloc

open LearnFairAlloc LearnFairAlloc.L2Aux

theorem solution (n m : ℕ) (d : Fin (n - 1) → ℕ) (hd : IsValidKnifePos n m d)
    (t b : Fin n) :
    partBundle n m (knifeFamily n m d t) b = basicBundle n m d b ∨
      ∃ r ∈ boundaryItems n m d,
        partBundle n m (knifeFamily n m d t) b = insert r (basicBundle n m d b) := by
  classical
  have hsub : basicBundle n m d b ⊆ partBundle n m (knifeFamily n m d t) b := by
    intro x hx
    simp only [basicBundle, Finset.mem_filter] at hx
    exact hx.2 t
  have huniq : ∀ x ∈ partBundle n m (knifeFamily n m d t) b,
      ∀ y ∈ partBundle n m (knifeFamily n m d t) b,
      x ∉ basicBundle n m d b → y ∉ basicBundle n m d b → x = y := by
    intro x hx y hy hxb hyb
    simp only [basicBundle, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hxb hyb
    obtain ⟨t1, ht1⟩ := hxb
    obtain ⟨t2, ht2⟩ := hyb
    simp only [partBundle, Finset.mem_filter, Finset.mem_univ, true_and, ext_family] at hx hy ht1 ht2
    apply Fin.ext
    split_ifs at hx hy ht1 ht2 <;> omega
  by_cases h : partBundle n m (knifeFamily n m d t) b ⊆ basicBundle n m d b
  · exact Or.inl (Finset.Subset.antisymm h hsub)
  · right
    obtain ⟨r, hrS, hrb⟩ := Finset.not_subset.1 h
    refine ⟨r, ?_, ?_⟩
    · simp only [boundaryItems, Finset.mem_filter, Finset.mem_univ, true_and]
      intro b' hb'
      by_cases hbb : b' = b
      · exact hrb (hbb ▸ hb')
      · have h1 : r ∈ partBundle n m (knifeFamily n m d t) b' := by
          simp only [basicBundle, Finset.mem_filter] at hb'
          exact hb'.2 t
        exact disj n m d hd t b b' hbb r h1 hrS
    · ext x
      simp only [Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxb : x ∈ basicBundle n m d b
        · exact Or.inr hxb
        · exact Or.inl (huniq x hx r hrS hxb hrb)
      · rintro (rfl | hx)
        · exact hrS
        · exact hsub hx
