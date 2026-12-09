-- Prove2me | solution 1 for Noba2021.Bridges.locallyFiniteFirstMarkedAtom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:37:27.16759+00:00
-- url     : https://prove2.me/submissions/98d8a9cc-45d0-4f35-a4ea-693e5f2143e2

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (A : Set (ℝ≥0 × ℝ)) (hA : A.Nonempty)
    (hpos : ∀ a∈A, 0 < a.1)
    (hSimple : Set.InjOn Prod.fst A)
    (hLocal : ∀ t : ℝ≥0, {a∈A | a.1≤t}.Finite) :
    let M := Measure.sum (fun a : A => Measure.dirac a.val)
    ∃ a : A, (∀ b : A, a.val.1≤b.val.1) ∧
      (∀ t<a.val.1, M.restrict (Ioc 0 t ×ˢ (univ : Set ℝ))=0) ∧
      M.restrict (Ioc 0 a.val.1 ×ˢ (univ : Set ℝ))=Measure.dirac a.val := by
  classical
  dsimp only
  let M := Measure.sum (fun a : A => Measure.dirac a.val)
  obtain ⟨u,hu⟩ := hA
  let S := {a∈A | a.1≤u.1}
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image S Prod.fst (hLocal u.1) ⟨u,hu,le_rfl⟩
  let b₀ : A := ⟨a,ha.1⟩
  have hb (b : A) : b₀.val.1≤b.val.1 := by
    by_cases h : b.val.1≤u.1
    · exact hmin b.val ⟨b.2,h⟩
    · exact ha.2.trans (lt_of_not_ge h).le
  refine ⟨b₀,hb,?_,?_⟩
  · intro t ht
    let B := Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ)
    have hBM : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
    have H (b : A) : (Measure.dirac b.val).restrict B=0 := by
      have hn : b.val∉B := fun h => ht.not_ge ((hb b).trans h.1.2)
      rw [restrict_dirac' hBM,if_neg hn]
    change M.restrict B=0
    rw [show M=Measure.sum (fun a : A => Measure.dirac a.val) from rfl,Measure.restrict_sum _ hBM]
    simp [H]
  · let B := Ioc (0:ℝ≥0) b₀.val.1 ×ˢ (univ : Set ℝ)
    have hBM : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
    have hmem : b₀.val∈B := ⟨⟨hpos _ b₀.2,le_rfl⟩,mem_univ _⟩
    have He (b : A) (hn : b≠b₀) : (Measure.dirac b.val).restrict B=0 := by
      have hN : b.val∉B := fun h => hn (Subtype.ext (hSimple b.2 b₀.2 (h.1.2.antisymm (hb b))))
      rw [restrict_dirac' hBM,if_neg hN]
    change M.restrict B=Measure.dirac b₀.val
    rw [show M=Measure.sum (fun a : A => Measure.dirac a.val) from rfl,Measure.restrict_sum _ hBM]
    ext s hs
    rw [Measure.sum_apply _ hs,tsum_eq_single b₀]
    · rw [restrict_dirac' hBM,if_pos hmem]
    · intro b h
      rw [He b h]; simp
