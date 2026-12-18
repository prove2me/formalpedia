-- Prove2me | solution 1 for SelectionBiasReg.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:49:44.683274+00:00
-- url     : https://prove2.me/submissions/d0458976-b50a-4887-848b-f4a97f80c484

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

namespace SCC

lemma cMid_pos {η : ℝ} (hη : 0 < η) : 0 < cMid η := by unfold cMid; linarith
lemma eta_lt_cMid {η : ℝ} (hη1 : η < 1) : η < cMid η := by unfold cMid; linarith
lemma cMid_lt_one {η : ℝ} (hη1 : η < 1) : cMid η < 1 := by unfold cMid; linarith

lemma measurable_unif : Measurable unifDensity :=
  (measurable_const.indicator measurableSet_Icc)

lemma measurable_step (η : ℝ) : Measurable (stepDensity η) := by
  unfold stepDensity
  exact (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).add
    (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))

lemma unif_apply (t : ℝ) : unifDensity t = if t ∈ Set.Icc (0:ℝ) 1 then 1 else 0 := by
  unfold unifDensity; simp [Set.indicator_apply]

lemma step_apply (η t : ℝ) : stepDensity η t =
    (if t ∈ Set.Icc (0:ℝ) (1/2) then η / cMid η else 0) +
    (if t ∈ Set.Ioc (1/2:ℝ) 1 then 1 / cMid η else 0) := by
  unfold stepDensity; simp [Set.indicator_apply]

lemma unif_mem : unifDensity ∈ noisesNonneg := by
  refine ⟨⟨measurable_unif, ?_, ?_⟩, ?_, ?_⟩
  · intro t; rw [unif_apply]; split_ifs <;> norm_num
  · have : (fun t => ENNReal.ofReal (unifDensity t)) = (Set.Icc (0:ℝ) 1).indicator 1 := by
      funext t; rw [unif_apply]; simp only [Set.indicator_apply]; split_ifs <;> simp
    rw [this, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; simp
  · intro t ht; rw [unif_apply, if_neg]; simp only [Set.mem_Icc, not_and, not_le]; intro h; linarith
  · intro t ht; rw [unif_apply, if_pos ⟨ht.1.le, ht.2.le⟩]; norm_num

lemma step_mem {η : ℝ} (hη : 0 < η) (hη1 : η < 1) : stepDensity η ∈ noisesNonneg := by
  have hc := cMid_pos hη
  refine ⟨⟨measurable_step η, ?_, ?_⟩, ?_, ?_⟩
  · intro t; rw [step_apply]
    have : 0 ≤ η / cMid η := by positivity
    have : 0 ≤ 1 / cMid η := by positivity
    split_ifs <;> linarith
  · have : (fun t => ENNReal.ofReal (stepDensity η t)) = fun t =>
        ENNReal.ofReal (η / cMid η) * (Set.Icc (0:ℝ) (1/2)).indicator 1 t +
        ENNReal.ofReal (1 / cMid η) * (Set.Ioc (1/2:ℝ) 1).indicator 1 t := by
      funext t; rw [step_apply]
      by_cases h1 : t ∈ Set.Icc (0:ℝ) (1/2)
      · have h2 : t ∉ Set.Ioc (1/2:ℝ) 1 := fun h => by linarith [h.1, h1.2]
        rw [if_pos h1, if_neg h2, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; simp
      · by_cases h2 : t ∈ Set.Ioc (1/2:ℝ) 1
        · rw [if_neg h1, if_pos h2, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; simp
        · rw [if_neg h1, if_neg h2, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; simp
    rw [this, lintegral_add_left]
    · rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Icc),
        lintegral_const_mul _ (measurable_one.indicator measurableSet_Ioc)]
      rw [lintegral_indicator_one measurableSet_Icc,
        lintegral_indicator_one measurableSet_Ioc, Real.volume_Icc, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [ENNReal.ofReal_eq_one]
      unfold cMid at *; field_simp; ring
    · exact measurable_const.mul (measurable_one.indicator measurableSet_Icc)
  · intro t ht; rw [step_apply, if_neg, if_neg]; norm_num
    · simp only [Set.mem_Ioc, not_and, not_le]; intro h; linarith
    · simp only [Set.mem_Icc, not_and, not_le]; intro h; linarith
  · intro t ht; rw [step_apply]
    have : 0 < η / cMid η := by positivity
    have : 0 < 1 / cMid η := by positivity
    by_cases h : t ≤ 1/2
    · rw [if_pos ⟨ht.1.le, h⟩, if_neg (fun h' => by linarith [h'.1])]; linarith
    · rw [if_neg (fun h' => h h'.2), if_pos ⟨lt_of_not_ge h, ht.2.le⟩]; linarith

variable {X : Type*} [MeasurableSpace X]

lemma const_mem {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (constSelector η : X → ℝ → ℝ) ∈ selectorsEta η := by
  refine ⟨measurable_const, fun x y => ⟨(eta_lt_cMid hη1).le, (cMid_lt_one hη1).le⟩⟩

lemma stepSel_mem {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {f : X → ℝ} (hf : Measurable f) :
    stepSelector η f ∈ selectorsEta η := by
  refine ⟨?_, fun x y => ?_⟩
  · have hf1 : Measurable (fun p : X × ℝ => f p.1) := hf.comp measurable_fst
    unfold stepSelector Function.uncurry
    refine Measurable.ite (measurableSet_le measurable_snd (hf1.add measurable_const)) measurable_const
      (Measurable.ite (measurableSet_le measurable_snd (hf1.add measurable_const)) measurable_const
        measurable_const)
  · unfold stepSelector; split_ifs <;> constructor <;> linarith

lemma selectorsEta_isSelector {η : ℝ} (hη : 0 < η) {s : X → ℝ → ℝ} (hs : s ∈ selectorsEta η) :
    IsSelector s := ⟨hs.1, fun x y => ⟨hη.le.trans (hs.2 x y).1, (hs.2 x y).2⟩⟩

lemma kernel_eq (η : ℝ) (hη : 0 < η) (f : X → ℝ) (x : X) (y : ℝ) :
    obsKernel f (stepSelector η f) unifDensity x y =
      obsKernel f (constSelector η) (stepDensity η) x y := by
  have hc := cMid_pos hη
  unfold obsKernel constSelector stepSelector
  rw [unif_apply, step_apply]
  by_cases h0 : y - f x < 0
  · have a1 : ¬ (y - f x ∈ Set.Icc (0:ℝ) 1) := fun h => by linarith [h.1]
    have a2 : ¬ (y - f x ∈ Set.Icc (0:ℝ) (1/2)) := fun h => by linarith [h.1]
    have a3 : ¬ (y - f x ∈ Set.Ioc (1/2:ℝ) 1) := fun h => by linarith [h.1]
    rw [if_neg a1, if_neg a2, if_neg a3]; simp
  by_cases h1 : y - f x ≤ 1/2
  · have b0 : y ≤ f x + 1/2 := by linarith
    have a1 : (y - f x ∈ Set.Icc (0:ℝ) 1) := ⟨by linarith, by linarith⟩
    have a2 : (y - f x ∈ Set.Icc (0:ℝ) (1/2)) := ⟨by linarith, h1⟩
    have a3 : ¬ (y - f x ∈ Set.Ioc (1/2:ℝ) 1) := fun h => by linarith [h.1]
    rw [if_pos b0, if_pos a1, if_pos a2, if_neg a3]
    field_simp; ring
  by_cases h2 : y - f x ≤ 1
  · have b0 : ¬ (y ≤ f x + 1/2) := by intro h; linarith
    have b1 : y ≤ f x + 1 := by linarith
    have a1 : (y - f x ∈ Set.Icc (0:ℝ) 1) := ⟨by linarith, h2⟩
    have a2 : ¬ (y - f x ∈ Set.Icc (0:ℝ) (1/2)) := fun h => h1 h.2
    have a3 : (y - f x ∈ Set.Ioc (1/2:ℝ) 1) := ⟨by linarith, h2⟩
    rw [if_neg b0, if_pos b1, if_pos a1, if_neg a2, if_pos a3]
    field_simp; ring
  · have a1 : ¬ (y - f x ∈ Set.Icc (0:ℝ) 1) := fun h => h2 h.2
    have a2 : ¬ (y - f x ∈ Set.Icc (0:ℝ) (1/2)) := fun h => h1 h.2
    have a3 : ¬ (y - f x ∈ Set.Ioc (1/2:ℝ) 1) := fun h => h2 h.2
    rw [if_neg a1, if_neg a2, if_neg a3]; simp

lemma stepSel_ne {η : ℝ} (hη1 : η < 1) (f : X → ℝ) (x : X) (y : ℝ) :
    stepSelector η f x y ≠ constSelector η x y := by
  have h1 := eta_lt_cMid hη1
  have h2 := cMid_lt_one hη1
  unfold stepSelector constSelector
  split_ifs <;> intro h <;> linarith

lemma prod_univ_pos (μ : Measure X) [IsProbabilityMeasure μ] {A : Set (X × ℝ)}
    (hA : A = Set.univ) : 0 < (μ.prod volume) A := by
  rw [hA, ← Set.univ_prod_univ, Measure.prod_prod]; simp

end SCC

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.SCC in
theorem solution {X : Type*} [MeasurableSpace X] (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (F : Set (X → ℝ)) (hF : ∀ f ∈ F, Measurable f) (hFne : F.Nonempty) (D : Set (Measure X))
    (hD : ∀ μ ∈ D, IsProbabilityMeasure μ) (hDne : D.Nonempty) :
    ¬ Condition3 F (selectorsEta η) D noisesNonneg := by
  intro h
  obtain ⟨f, hf⟩ := hFne
  obtain ⟨μ, hμ⟩ := hDne
  haveI := hD μ hμ
  refine h μ hμ _ (stepSel_mem hη hη1 (hF f hf)) _ (const_mem hη hη1)
    (prod_univ_pos μ (Set.eq_univ_of_forall fun p => stepSel_ne hη1 f p.1 p.2))
    f hf f hf _ unif_mem _ (step_mem hη hη1) ?_
  exact Filter.Eventually.of_forall (fun p => kernel_eq η hη f p.1 p.2)
