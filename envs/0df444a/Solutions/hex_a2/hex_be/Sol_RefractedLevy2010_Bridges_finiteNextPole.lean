-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteNextPole
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:15.924647+00:00
-- url     : https://prove2.me/submissions/ae59c0eb-aeb7-49ff-85db-dcb855b1df10

import Mathlib

open Set Finset
noncomputable section

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (h : Function.Injective a) (i₀ : ι) (h0 : a i₀ = 0) (hNeg : ∀ i ≠ i₀, a i < 0) :
    ∃ succ : ι → ι, (∀ i ≠ i₀,
      a i < a (succ i) ∧ (∀ j, a j ≤ a i ∨ a (succ i) ≤ a j)) ∧
      (∀ t < (0:ℝ), (∀ i, t ≠ a i) → (∃ i, a i < t) →
        ∃ i ≠ i₀, t ∈ Ioo (a i) (a (succ i)) ) := by
  classical
  let after (i : ι) := (Finset.univ.filter fun j => a i < a j).image a
  have hNE (i : ι) (hi : i ≠ i₀) : (after i).Nonempty :=
    ⟨a i₀,mem_image.mpr ⟨i₀,mem_filter.mpr ⟨mem_univ _,h0.symm ▸ hNeg i hi⟩,rfl⟩⟩
  have existsSucc (i : ι) : ∃ j, (i ≠ i₀ → a i < a j ∧ ∀ k, a k ≤ a i ∨ a j ≤ a k) := by
    by_cases hi : i = i₀
    · exact ⟨i,fun H => False.elim (H hi)⟩
    · let w := (after i).min' (hNE i hi)
      obtain ⟨j,hj,he⟩ := mem_image.mp ((after i).min'_mem (hNE i hi))
      refine ⟨j,fun _ => ⟨(mem_filter.mp hj).2,?_⟩⟩
      intro k
      by_cases hk : a k ≤ a i
      · exact Or.inl hk
      · exact Or.inr (he ▸ (after i).min'_le (a k)
          (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hk⟩,rfl⟩))
  choose succ hsucc using existsSucc
  refine ⟨succ,hsucc,?_⟩
  intro t ht hNot hBelow
  let pre := (Finset.univ.filter fun j => a j < t).image a
  obtain ⟨j,hj⟩ := hBelow
  have hPre : pre.Nonempty := ⟨a j,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩⟩
  obtain ⟨i,hi,hMax⟩ := mem_image.mp (pre.max'_mem hPre)
  have hit : a i < t := (mem_filter.mp hi).2
  have hni : i ≠ i₀ := fun H => (by simpa [H,h0] using hit : 0 < t).not_ge ht.le
  have hNext := (hsucc i hni).1
  refine ⟨i,hni,hit,?_⟩
  by_contra H
  have hst : a (succ i) < t := lt_of_le_of_ne (le_of_not_gt H) (Ne.symm (hNot _))
  have hle := pre.le_max' (a (succ i)) (mem_image.mpr
    ⟨succ i,mem_filter.mpr ⟨mem_univ _,hst⟩,rfl⟩)
  exact hNext.not_ge (hMax.symm ▸ hle)
