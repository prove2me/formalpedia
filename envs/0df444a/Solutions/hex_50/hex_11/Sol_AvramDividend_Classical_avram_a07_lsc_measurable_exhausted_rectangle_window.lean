-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_measurable_exhausted_rectangle_window
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:38:18.967718+00:00
-- url     : https://prove2.me/submissions/8765aa6f-f000-483d-8b26-93a7fbb9365c

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Prod
open MeasureTheory MeasurableSpace Set
open scoped ENNReal
noncomputable section

/-- Extend prefix evaluations to the finite rectangular restriction. -/
private theorem a07_finite_rectangle {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure (ℝ × ℝ)) (s t : ℝ) (B : Set ℝ)
    (hB : MeasurableSet B)
    (hf : ∀ ω, M ω (Ioc s t ×ˢ B) < ⊤)
    (hRect : ∀ u : ℝ, u ≤ t → ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun ω => M ω (Ioc s u ×ˢ A))) :
    Measurable (fun ω => (M ω).restrict (Ioc s t ×ˢ B)) := by
  let C : Set (Set ℝ) := range Iic
  let D : Set (Set ℝ) := {A | MeasurableSet A}
  let S : Set (Set (ℝ × ℝ)) := image2 (· ×ˢ ·) C D
  have hspan : IsCountablySpanning C := by
    refine ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨(n : ℝ),rfl⟩, ?_⟩
    ext r
    simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n,hn.le⟩
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) = generateFrom S :=
    (generateFrom_eq_prod (borel_eq_generateFrom_Iic ℝ).symm
      generateFrom_measurableSet hspan isCountablySpanning_measurableSet).symm
  have hpi : IsPiSystem S := isPiSystem_Iic.prod isPiSystem_measurableSet
  let (ω : Ω) : IsFiniteMeasure ((M ω).restrict (Ioc s t ×ˢ B)) :=
    ⟨by simpa using hf ω⟩
  apply Measurable.measure_of_isPiSystem hgen hpi
  · rintro _ ⟨L,⟨u,rfl⟩,A,hA,rfl⟩
    change MeasurableSet A at hA
    simp only [Measure.restrict_apply (measurableSet_Iic.prod hA),prod_inter_prod]
    have heq : Iic u ∩ Ioc s t = Ioc s (min u t) := by
      ext r
      simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
      tauto
    rw [heq]
    exact hRect (min u t) (min_le_right _ _) (A ∩ B) (hA.inter hB)
  · simpa using hRect t le_rfl B hB

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure (ℝ × ℝ)) (s : ℝ) (T : ℕ → ℝ)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hTmono : Monotone T) (hBmono : Monotone B)
    (hf : ∀ n ω, M ω (Ioc s (T n) ×ˢ B n) < ⊤)
    (hRect : ∀ n (u : ℝ), u ≤ T n → ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun ω => M ω (Ioc s u ×ˢ A))) :
    Measurable (fun ω => (M ω).restrict (⋃ n, Ioc s (T n) ×ˢ B n)) := by
  let W : ℕ → Set (ℝ × ℝ) := fun n => Ioc s (T n) ×ˢ B n
  have hWm (n : ℕ) : MeasurableSet (W n) := measurableSet_Ioc.prod (hB n)
  have hWmono : Monotone W := fun i j hij =>
    Set.prod_mono (Ioc_subset_Ioc_right (hTmono hij)) (hBmono hij)
  have hRestr (n : ℕ) : Measurable (fun ω => (M ω).restrict (W n)) :=
    a07_finite_rectangle M s (T n) (B n) (hB n) (hf n) (hRect n)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hMon : Monotone (fun n => A ∩ W n) :=
    fun i j hij => inter_subset_inter_right _ (hWmono hij)
  have heq : (fun ω => (M ω).restrict (⋃ n, W n) A) =
      fun ω => ⨆ n, (M ω).restrict (W n) A := by
    funext ω
    simp only [Measure.restrict_apply hA,inter_iUnion]
    rw [hMon.measure_iUnion]
  change Measurable (fun ω => (M ω).restrict (⋃ n, W n) A)
  rw [heq]
  exact Measurable.iSup fun n => (Measure.measurable_coe hA).comp (hRestr n)
