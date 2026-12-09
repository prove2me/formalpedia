-- Prove2me | solution 1 for Noba2021.Bridges.finiteJumpAveragedPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:51:43.405036+00:00
-- url     : https://prove2.me/submissions/fdf54065-53d2-47dd-9e77-0da5c9747d07

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hf : Monotone f ∨ Antitone f) (h01 : ∀ t, f t ∈ Icc 0 1) (a : ℝ) :
    let g (t : ℝ) := (Ioo 0 a).indicator (fun y => ∫ z, f (y+z) ∂μ) t
    Measurable g ∧ (∀ t, ‖g t‖ ≤ 1) ∧ {t | ¬ ContinuousAt g t}.Countable := by
  dsimp only
  let G (y : ℝ) := ∫ z, f (y+z) ∂μ
  let g := (Ioo 0 a).indicator G
  have hm := hf.elim Monotone.measurable Antitone.measurable
  have hI (y : ℝ) : Integrable (fun z => f (y+z)) μ :=
    Integrable.of_bound (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (h01 _).1]
        exact (h01 _).2))
  have hG01 (y : ℝ) : G y ∈ Icc 0 1 := by
    refine ⟨integral_nonneg (fun z => (h01 _).1),?_⟩
    have H := integral_mono (hI y) (integrable_const (1:ℝ)) (fun z => (h01 _).2)
    simpa only [integral_const,probReal_univ,one_smul] using H
  have hG : Monotone G ∨ Antitone G := by
    rcases hf with h|h
    · exact Or.inl (fun x y hxy => integral_mono (hI x) (hI y)
        (fun z => h (add_le_add_left hxy z)))
    · exact Or.inr (fun x y hxy => integral_mono (hI y) (hI x)
        (fun z => h (add_le_add_left hxy z)))
  have hb (t : ℝ) : ‖g t‖ ≤ 1 := by
    by_cases h : t ∈ Ioo (0:ℝ) a
    · rw [show g t = G t from indicator_of_mem h _,Real.norm_of_nonneg (hG01 t).1]
      exact (hG01 t).2
    · simp [g,h]
  refine ⟨(hG.elim Monotone.measurable Antitone.measurable).indicator measurableSet_Ioo,hb,?_⟩
  let E : Set ℝ := {t | ¬ ContinuousAt G t} ∪ {0,a}
  have hEc : E.Countable :=
    (hG.elim Monotone.countable_not_continuousAt Antitone.countable_not_continuousAt).union
      (Set.Finite.countable (by simp : ({0,a} : Set ℝ).Finite))
  apply hEc.mono
  intro t ht
  by_contra htE
  have hc : ContinuousAt G t := by
    by_contra hhc
    exact htE (Or.inl hhc)
  have ht0 : t ≠ 0 := fun h => htE (Or.inr (h ▸ by simp))
  have hta : t ≠ a := fun h => htE (Or.inr (h ▸ by simp))
  by_cases h : t ∈ Ioo (0:ℝ) a
  · have hev : ∀ᶠ y in 𝓝 t, y ∈ Ioo (0:ℝ) a := isOpen_Ioo.mem_nhds h
    have he : G =ᶠ[𝓝 t] g := hev.mono (fun y hy => (indicator_of_mem hy _).symm)
    apply ht
    change Tendsto g (𝓝 t) (𝓝 (g t))
    rw [show g t = G t from indicator_of_mem h _]
    exact hc.tendsto.congr' he
  · have h' : t ∈ (Icc (0:ℝ) a)ᶜ := by
      intro hh
      exact h ⟨lt_of_le_of_ne hh.1 ht0.symm,lt_of_le_of_ne hh.2 hta⟩
    have hev : ∀ᶠ y in 𝓝 t, y ∈ (Icc (0:ℝ) a)ᶜ := isClosed_Icc.isOpen_compl.mem_nhds h'
    have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t] g :=
      hev.mono
        (fun y hy => (indicator_of_notMem (fun hy' => hy ⟨hy'.1.le,hy'.2.le⟩) _).symm)
    apply ht
    change Tendsto g (𝓝 t) (𝓝 (g t))
    rw [show g t = 0 from indicator_of_notMem h _]
    exact tendsto_const_nhds.congr' he
