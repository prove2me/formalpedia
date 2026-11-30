-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45MarkedWindowFilterGraphV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:39:36.44537+00:00
-- url     : https://prove2.me/submissions/2dc89ccb-29e3-4a71-95d8-d11cc322a1c2

import Mathlib
import Theorems.hex_f8.hex_79.Thm_Kyprianou_Ch04_exercise45AtomicWindowRestrictV1
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Restrict a sufficiently fine source window to an arbitrary separated mark set. -/
theorem solution (μ : Measure (ℝ × ℝ)) (H T : NNReal) (hTH : T ≤ H)
    (a c : ℝ) (hc : c < a) (ha : 0 < a)
    (A : Set (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hF : μ.restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | c ≤ |x|}) =
      ∑ p ∈ F, Measure.dirac p)
    (hmem : ∀ p, p ∈ F ↔ p ∈ A ∧ c ≤ |p.2|)
    (f l : NNReal → ℝ)
    (hgraph : ∀ t : NNReal, 0 < t → t ≤ T → ∀ x : ℝ,
      ((t:ℝ),x) ∈ A ↔ f t - l t = x ∧ x ≠ 0)
    (B : Set ℝ) (hB : MeasurableSet B) (hsep : B ⊆ {x : ℝ | a < |x|}) :
    ∃ G : Finset (ℝ × ℝ),
      μ.restrict (Ioc (0:ℝ) (T:ℝ) ×ˢ B) = ∑ p ∈ G, Measure.dirac p ∧
      ∀ p, p ∈ G ↔ ∃ t : NNReal, 0 < t ∧ f t ≠ l t ∧
        ((t:ℝ),f t-l t) ∈ Icc (0:ℝ) (T:ℝ) ×ˢ B ∧
        p = ((t:ℝ),f t-l t) := by
  let R := Ioc (0:ℝ) (T:ℝ) ×ˢ B
  let G := F.filter (fun p => p ∈ R)
  have hsub : R ⊆ Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | c ≤ |x|} := by
    intro p hp
    exact ⟨⟨hp.1.1,hp.1.2.trans (by exact_mod_cast hTH)⟩,(hc.trans (hsep hp.2)).le⟩
  have hEq := Kyprianou.Ch04.exercise45AtomicWindowRestrictV1 _ F hF R
    (measurableSet_Ioc.prod hB)
  rw [Measure.restrict_restrict (measurableSet_Ioc.prod hB),inter_eq_left.mpr hsub] at hEq
  refine ⟨G,?_,?_⟩
  · simpa only [G,R] using hEq
  intro p
  simp only [G,Finset.mem_filter,hmem]
  constructor
  · rintro ⟨⟨hp,_⟩,hr⟩
    let t : NNReal := ⟨p.1,hr.1.1.le⟩
    have ht : 0 < t := hr.1.1
    have htT : t ≤ T := by exact_mod_cast hr.1.2
    have hg := (hgraph t ht htT p.2).mp hp
    refine ⟨t,ht,sub_ne_zero.mp (hg.1.symm ▸ hg.2),?_,?_⟩
    · exact ⟨⟨ht.le,hr.1.2⟩,hg.1.symm ▸ hr.2⟩
    · exact Prod.ext rfl hg.1.symm
  · rintro ⟨t,ht,hne,hR,rfl⟩
    have htT : t ≤ T := by exact_mod_cast hR.1.2
    exact ⟨⟨(hgraph t ht htT _).mpr ⟨rfl,sub_ne_zero.mpr hne⟩,
      (hc.trans (hsep hR.2)).le⟩,⟨⟨ht,hR.1.2⟩,hR.2⟩⟩
