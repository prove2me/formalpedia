-- Prove2me | solution 1 for SellSuppInfo.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:42.987365+00:00
-- url     : https://prove2.me/submissions/4504ca76-a22a-4e72-8894-55946a609fd3

import Theorems.hex_e3.hex_4e.Thm_SellSuppInfo_value_vectors_compact_convex
import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType

open Set SellSuppInfo

private theorem pair_of_family {Ω A : Type*} [Fintype Ω] [Fintype A]
    (D : DecisionProblem Ω A) (πL πH : Signal Ω) :
    IsCompact (valueSet D πL πH) ∧ Convex ℝ (valueSet D πL πH) := by
  let π : Bool → Signal Ω := fun b => if b then πH else πL
  have ⟨hc,hv⟩ := value_vectors_compact_convex D π
  let P : (Bool → ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.proj false).prod (LinearMap.proj true)
  have he : valueSet D πL πH = P '' range (fun σ => fun i => V D σ (π i)) := by
    ext p
    constructor
    · rintro ⟨σ,rfl⟩
      exact ⟨_,⟨σ,rfl⟩,rfl⟩
    · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
      exact ⟨σ,rfl⟩
  rw [he]
  exact ⟨hc.image (P.continuous_of_finiteDimensional),hv.linear_image P⟩

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) : Convex ℝ (valueSet D πL πH) :=
  (pair_of_family D πL πH).2
