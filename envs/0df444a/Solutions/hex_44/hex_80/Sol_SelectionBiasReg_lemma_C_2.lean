-- Prove2me | solution 1 for SelectionBiasReg.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:46:33.076773+00:00
-- url     : https://prove2.me/submissions/1fe4cb4f-664b-482c-9c0f-a3c1a75118fe

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

namespace SC2

variable {X : Type*} [MeasurableSpace X]

lemma key (η : ℝ) (hη : 0 < η) (θ θ' : Tuple X) (hfm : Measurable θ.f) (hfm' : Measurable θ'.f)
    (hs : θ.s ∈ selectorsEta η) (hq : θ.q ∈ noisesNonneg) (hq' : θ'.q ∈ noisesNonneg)
    (hpos : 0 < θ.D {x | θ.f x < θ'.f x}) :
    ¬ (θ.kernel =ᵐ[θ.D.prod volume] θ'.kernel) := by
  intro hk
  set A : Set (X × ℝ) := {p | θ.f p.1 < θ'.f p.1 ∧ θ.f p.1 < p.2 ∧
    p.2 < θ.f p.1 + min (θ'.f p.1 - θ.f p.1) 1 / 2} with hAdef
  have hf1 : Measurable (fun p : X × ℝ => θ.f p.1) := hfm.comp measurable_fst
  have hf2 : Measurable (fun p : X × ℝ => θ'.f p.1) := hfm'.comp measurable_fst
  have hA : MeasurableSet A := by
    refine (measurableSet_lt hf1 hf2).inter ((measurableSet_lt hf1 measurable_snd).inter
      (measurableSet_lt measurable_snd ?_))
    exact hf1.add (((hf2.sub hf1).min measurable_const).div_const 2)
  have hsub : A ⊆ {p | ¬ θ.kernel p = θ'.kernel p} := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only [Set.mem_setOf_eq, Tuple.kernel, obsKernel]
    have hm : min (θ'.f x - θ.f x) 1 ≤ 1 := min_le_right _ _
    have hm' : min (θ'.f x - θ.f x) 1 ≤ θ'.f x - θ.f x := min_le_left _ _
    have ht : y - θ.f x ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hpos1 : 0 < θ.q (y - θ.f x) := hq.2.2 _ ht
    have hs1 : η ≤ θ.s x y := (hs.2 x y).1
    have hz : θ'.q (y - θ'.f x) = 0 := hq'.2.1 _ (by linarith)
    rw [hz, mul_zero]
    exact (mul_pos (lt_of_lt_of_le hη hs1) hpos1).ne'
  rw [Filter.EventuallyEq, ae_iff] at hk
  have hA0 : (θ.D.prod volume) A = 0 := measure_mono_null hsub hk
  rw [Measure.prod_apply hA] at hA0
  rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hA)] at hA0
  rw [Filter.EventuallyEq, ae_iff] at hA0
  apply hpos.ne'
  refine measure_mono_null ?_ hA0
  intro x hx
  simp only [Set.mem_setOf_eq, Pi.zero_apply] at hx ⊢
  have : Prod.mk x ⁻¹' A = Set.Ioo (θ.f x) (θ.f x + min (θ'.f x - θ.f x) 1 / 2) := by
    ext y; simp [hAdef, hx]
  rw [this, Real.volume_Ioo]
  have : 0 < min (θ'.f x - θ.f x) 1 := lt_min (by linarith) one_pos
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  linarith

end SC2

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.SC2 in
theorem solution {X : Type*} [MeasurableSpace X] (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (F : Set (X → ℝ)) (hF : ∀ f ∈ F, Measurable f) (D : Set (Measure X))
    (hD : ∀ μ ∈ D, IsProbabilityMeasure μ) :
    Condition1 (cartesian F (selectorsEta η) D noisesNonneg) := by
  intro θ hθ θ' hθ' hDD hpos hk
  have hsplit : {x | θ.f x ≠ θ'.f x} ⊆ {x | θ.f x < θ'.f x} ∪ {x | θ'.f x < θ.f x} := by
    intro x hx; rcases lt_or_gt_of_ne hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hle := (measure_mono (μ := θ.D) hsplit).trans (measure_union_le _ _)
  by_cases h1 : 0 < θ.D {x | θ.f x < θ'.f x}
  · exact key η hη θ θ' (hF _ hθ.1) (hF _ hθ'.1) hθ.2.1 hθ.2.2.2 hθ'.2.2.2 h1 hk
  · have h2 : 0 < θ'.D {x | θ'.f x < θ.f x} := by
      rw [← hDD]
      rw [not_lt, nonpos_iff_eq_zero] at h1
      rw [h1, zero_add] at hle
      exact lt_of_lt_of_le hpos hle
    apply key η hη θ' θ (hF _ hθ'.1) (hF _ hθ.1) hθ'.2.1 hθ'.2.2.2 hθ.2.2.2 h2
    rw [← hDD]
    exact hk.symm
