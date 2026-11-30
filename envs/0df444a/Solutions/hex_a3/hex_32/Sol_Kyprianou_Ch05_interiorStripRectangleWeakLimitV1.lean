-- Prove2me | solution 1 for Kyprianou.Ch05.interiorStripRectangleWeakLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:38:23.571582+00:00
-- url     : https://prove2.me/submissions/4bddedf2-1272-4a7c-9c97-b445d1ddda49

import Theorems.hex_99.hex_d7.Thm_Kyprianou_Ch05_interiorStripRectangleNeighborhoodV1
import Theorems.hex_f2.hex_c8.Thm_Kyprianou_Ch05_piSystemWeakLimitOnFullOpenSupportV1
import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Interior rectangle limits determine probability weak convergence in the passage strip. -/
theorem solution {I : Type} (l : Filter I) [l.IsCountablyGenerated]
    (M : I → ProbabilityMeasure (Real × Real)) (R : ProbabilityMeasure (Real × Real))
    (hfull : (R : Measure (Real × Real)) (Ioi (0 : Real) ×ˢ Ioo (0 : Real) 1)ᶜ = 0)
    (hlim : ∀ a A b B : Real, 0 < a → a < A → 0 < b → b < B → B < 1 →
      Tendsto (fun i => M i (Ioc a A ×ˢ Ico b B)) l
        (nhds (R (Ioc a A ×ˢ Ico b B)))) :
    Tendsto M l (nhds R) := by
  let S₁ : Set (Set Real) := {s | ∃ a ∈ Ioi (0 : Real), ∃ A ∈ Ioi (0 : Real),
    a < A ∧ Ioc a A = s}
  let S₂ : Set (Set Real) := {s | ∃ b ∈ Ioo (0 : Real) 1, ∃ B ∈ Ioo (0 : Real) 1,
    b < B ∧ Ico b B = s}
  let S := Set.image2 (· ×ˢ ·) S₁ S₂
  have hS₁ : IsPiSystem S₁ := isPiSystem_Ioc_mem _ _
  have hS₂ : IsPiSystem S₂ := isPiSystem_Ico_mem _ _
  apply Kyprianou.Ch05.piSystemWeakLimitOnFullOpenSupportV1 l M R
    (Ioi 0 ×ˢ Ioo 0 1) (isOpen_Ioi.prod isOpen_Ioo) hfull S (hS₁.prod hS₂)
  · rintro _ ⟨_,⟨a,ha,A,hA,hAA,rfl⟩,_,⟨b,hb,B,hB,hBB,rfl⟩,rfl⟩
    exact measurableSet_Ioc.prod measurableSet_Ico
  · intro G hG z hz
    obtain ⟨a,A,b,B,ha,hAA,hb,hBB,hB,hn,hs⟩ :=
      Kyprianou.Ch05.interiorStripRectangleNeighborhoodV1 G hG z hz
    refine ⟨Ioc a A ×ˢ Ico b B,?_,hn,hs⟩
    exact ⟨_,⟨a,ha,A,ha.trans hAA,hAA,rfl⟩,_,⟨b,⟨hb,hBB.trans hB⟩,
      B,⟨hb.trans hBB,hB⟩,hBB,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨a,ha,A,hA,hAA,rfl⟩,_,⟨b,hb,B,hB,hBB,rfl⟩,rfl⟩
    exact hlim a A b B ha hAA hb.1 hBB hB.2
