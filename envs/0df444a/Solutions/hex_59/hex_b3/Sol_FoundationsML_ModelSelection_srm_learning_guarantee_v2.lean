-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_learning_guarantee_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:24:52.85702+00:00
-- url     : https://prove2.me/submissions/f3aacb2e-cb2d-43ba-83ed-dbb0747bccfb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_8e.hex_96.Thm_FoundationsML_ModelSelection_single_hypothesis_empirical_upper
import Theorems.hex_8f.hex_ff.Thm_FoundationsML_ModelSelection_finite_level_outer_deviation
import Theorems.hex_77.hex_30.Thm_FoundationsML_ModelSelection_srm_countable_separating_tests
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory
open FoundationsML.ModelSelection Set Classical
noncomputable section
set_option autoImplicit false
namespace SrmQuotient
universe u
open MeasurableSpace
variable {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y] {m : ℕ}

lemma sample_probe {r : Set (Fin m → X)} (hr : MeasurableSet r) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      (∀ (Y : Type u) [MeasurableSpace Y] (j : Y → X), (∀ s ∈ C, MeasurableSet (j ⁻¹' s)) →
        MeasurableSet ((fun S : Fin m → Y => j ∘ S) ⁻¹' r)) ∧
      ∀ S T : Fin m → X, (∀ i, ∀ s ∈ C, S i ∈ s ↔ T i ∈ s) → (S ∈ r ↔ T ∈ r) := by
  rw [MeasurableSpace.pi_eq_generateFrom_projections] at hr
  induction r, hr using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    obtain ⟨i, a, ha, rfl⟩ := ht
    refine ⟨{a}, countable_singleton _, by simpa using ha, ?_, ?_⟩
    · intro Y _ j hj
      exact (hj a (by simp)).preimage (measurable_pi_apply i)
    · exact fun S T h => h i a (by simp)
  | empty => exact ⟨∅, countable_empty, by simp⟩
  | compl t _ ih =>
    obtain ⟨C, hc, hm, hmj, he⟩ := ih
    exact ⟨C, hc, hm, fun Y _ j hj => (hmj Y j hj).compl, fun x y hxy => not_congr (he x y hxy)⟩
  | iUnion t _ ih =>
    choose C hc hm hj he using ih
    refine ⟨⋃ n, C n, countable_iUnion hc, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨i, hi⟩ := mem_iUnion.mp hs
      exact hm i s hi
    · intro Y _ j hx
      rw [preimage_iUnion]
      exact MeasurableSet.iUnion fun i => hj i Y j (fun s hs => hx s (mem_iUnion.mpr ⟨i,hs⟩))
    intro x y hxy
    simp only [mem_iUnion]
    exact exists_congr (fun i => he i x y (fun l s hs => hxy l s (mem_iUnion.mpr ⟨i,hs⟩)))

lemma real_probe {f : (Fin m → X) → ℝ} (hf : Measurable f) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      ∀ (Y : Type u) [MeasurableSpace Y] (j : Y → X), (∀ s ∈ C, MeasurableSet (j ⁻¹' s)) →
        Measurable (fun S : Fin m → Y => f (j ∘ S)) := by
  choose C hc hm hj _ using fun n =>
    sample_probe (hf (measurableSet_natGeneratingSequence (α := ℝ) n))
  refine ⟨⋃ n, C n, countable_iUnion hc, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact hm i s hi
  intro Y _ j hx
  rw [← generateFrom_natGeneratingSequence ℝ]
  apply measurable_generateFrom
  rintro _ ⟨n, rfl⟩
  exact hj n Y j (fun s hs => hx s (mem_iUnion.mpr ⟨n,hs⟩))

lemma gather (hm : 2 ≤ m) {c : X → ℝ} (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hcm : Measurable c) {Hk : ℕ → Set (X → ℝ)}
    (hb : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hM : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hR : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    {r : Set (Fin m → X)} (hr : MeasurableSet r) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      (∀ x y : X, (∀ s ∈ C, x ∈ s ↔ y ∈ s) → c x = c y ∧ ∀ k, 1 ≤ k → ∀ h ∈ Hk k, h x = h y) ∧
      (∀ (Y : Type u) [MeasurableSpace Y] (j : Y → X), (∀ s ∈ C, MeasurableSet (j ⁻¹' s)) →
        MeasurableSet ((fun S : Fin m → Y => j ∘ S) ⁻¹' r) ∧
        ∀ k, 1 ≤ k → Measurable (fun S : Fin m → Y => EmpiricalRademacherComplexity (Hk k) (j ∘ S))) ∧
      ∀ S T : Fin m → X, (∀ i, ∀ s ∈ C, S i ∈ s ↔ T i ∈ s) → (S ∈ r ↔ T ∈ r) := by
  obtain ⟨A, ha, ham, ha'⟩ := srm_countable_separating_tests hm hb hM hR
  obtain ⟨B, hb, hbm, hb', hb''⟩ := sample_probe hr
  choose E he hem he' using fun k : ℕ => real_probe (hR (k+1) (by omega))
  let F := {x | c x = 1}
  refine ⟨insert F (A ∪ B ∪ ⋃ n, E n), ((ha.union hb).union (countable_iUnion he)).insert _, ?_, ?_, ?_, ?_⟩
  · rintro s (rfl|((hs|hs)|hs))
    · exact measurableSet_eq_fun hcm measurable_const
    · exact ham _ hs
    · exact hbm _ hs
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hs
      exact hem i s hi
  · intro x y hxy
    refine ⟨?_, ha' x y (fun s hs => hxy s (by simp [hs]))⟩
    have hx : c x = 1 ↔ c y = 1 := hxy F (by simp)
    have := hc x
    have := hc y
    grind
  · intro Y _ j hj
    refine ⟨hb' Y j (fun s hs => hj s (by simp [hs])), ?_⟩
    rintro (_|k) hk
    · omega
    exact he' k Y j (fun s hs => hj s (by simp [show ∃ i, s ∈ E i from ⟨k, hs⟩]))
  · exact fun S T h => hb'' _ _ (fun i s hs => h i s (by simp [hs]))

lemma code_space (hm : 2 ≤ m) {c : X → ℝ} (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hcm : Measurable c) {Hk : ℕ → Set (X → ℝ)}
    (hb : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hM : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hR : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    {r : Set (Fin m → X)} (hr : MeasurableSet r) :
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (q : X → Y) (j : Y → X),
      CountablySeparated Y ∧ Measurable q ∧
      (∀ g : Y → ℝ, Measurable (g ∘ q) → Measurable g) ∧
      (∀ x, c (j (q x)) = c x ∧ ∀ k, 1 ≤ k → ∀ h ∈ Hk k, h (j (q x)) = h x) ∧
      (∀ k, 1 ≤ k → Measurable (fun S : Fin m → Y => EmpiricalRademacherComplexity (Hk k) (j ∘ S))) ∧
      MeasurableSet ((fun S : Fin m → Y => j ∘ S) ⁻¹' r) ∧
      ∀ S : Fin m → X, j ∘ (q ∘ S) ∈ r ↔ S ∈ r := by
  obtain ⟨C,hC,hme,hpt,hprod,hr'⟩ := gather hm hc hcm hb hM hR hr
  let v : X → (C → Prop) := fun x s => x ∈ s.val
  let Y := ↥(Set.range v)
  let q : X → Y := rangeFactorization v
  let : MeasurableSpace Y := MeasurableSpace.map q inferInstance
  have hq : Function.Surjective q := rangeFactorization_surjective
  let j : Y → X := Function.surjInv hq
  have hqj : ∀ y, q (j y) = y := Function.surjInv_eq hq
  have hp : ∀ x, ∀ s ∈ C, j (q x) ∈ s ↔ x ∈ s := by
    intro x s hs
    exact Iff.of_eq (congrArg (fun y : Y => y.val ⟨s,hs⟩) (hqj (q x)))
  have hj : ∀ s ∈ C, MeasurableSet (j ⁻¹' s) := by
    intro s hs
    apply map_def.mpr
    have : q ⁻¹' (j ⁻¹' s) = s := Set.ext (fun x => hp x s hs)
    rw [this]
    exact hme s hs
  obtain ⟨hmeR, hmeW⟩ := hprod Y j hj
  refine ⟨Y, inferInstance, q, j, ?_, Measurable.of_le_map le_rfl, ?_,
    fun x => hpt _ _ (hp x), hmeW, hmeR, fun S => hr' _ _ (fun i => hp (S i))⟩
  · let : Countable C := hC.to_subtype
    let b : C → Set Y := fun s => {y | y.val s}
    refine ⟨⟨range b, countable_range b, ?_, ?_⟩⟩
    · rintro _ ⟨s,rfl⟩
      exact map_def.mpr (hme s.val s.property)
    · intro x _ y _ hxy
      apply Subtype.ext
      ext s
      exact hxy (b s) (mem_range_self s)
  · intro g hg s hs
    exact map_def.mpr (hg hs)

omit [MeasurableSpace X] [MeasurableSpace Y] in
lemma rad_image (j : Y → X) (H : Set (X → ℝ)) (S : Fin m → Y) :
    EmpiricalRademacherComplexity ((fun h => h ∘ j) '' H) S =
      EmpiricalRademacherComplexity H (j ∘ S) := by
  simp only [EmpiricalRademacherComplexity, image_image, Function.comp_apply]

lemma rad_nn {H : Set (X → ℝ)} (hne : H.Nonempty)
    (hb : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) (D : Measure X) (m : ℕ) :
    0 ≤ RademacherComplexity D H m := by
  apply integral_nonneg
  intro S
  unfold EmpiricalRademacherComplexity
  apply mul_nonneg (by positivity)
  let F := fun (σ : Fin m → Bool) (h : X → ℝ) =>
    (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * h (S i)
  let e : (Fin m → Bool) → Fin m → Bool := fun σ i => !(σ i)
  have he : Function.Involutive e := by intro σ; ext; simp [e]
  obtain ⟨g,hg⟩ := hne
  have le : ∀ σ, F σ g ≤ sSup (F σ '' H) := by
    intro σ
    refine le_csSup ?_ ⟨g,hg,rfl⟩
    refine ⟨(1 / (m : ℝ)) * ∑ _ : Fin m, (1:ℝ), ?_⟩
    rintro _ ⟨h,hh,rfl⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    rcases hb h hh (S i) with hi | hi <;> cases σ i <;> norm_num [hi]
  have hsum : ∑ σ, F σ g = 0 := by
    have hflip := Fintype.sum_bijective e he.bijective (fun σ => -(F σ g)) (fun σ => F σ g) (by
      intro σ
      simp only [F, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold e
      cases σ i <;> simp)
    rw [Finset.sum_neg_distrib] at hflip
    linarith
  exact hsum ▸ Finset.sum_le_sum (s := Finset.univ) (fun σ _ => le σ)

lemma small_m (D : Measure X) [IsProbabilityMeasure D] (c : X → ℝ)
    (Hk : ℕ → Set (X → ℝ)) (hb : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty) (m : ℕ) (hm : 0 < m) (h2 : (m : ℝ) ≤ 2)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (h : X → ℝ) :
    GeneralizationError D c h ≤
        sInf ((fun g => GeneralizationError D c g +
            2 * RademacherComplexity D (Hk (LeastIndex Hk g)) m +
            Real.sqrt (Real.log (LeastIndex Hk g) / m)) '' (⋃ k ≥ 1, Hk k)) +
        Real.sqrt (2 * Real.log (3 / δ) / m) := by
  have h1 : GeneralizationError D c h ≤ 1 := measureReal_le_one
  apply h1.trans
  apply le_add_of_nonneg_of_le
  · refine le_csInf (hHne.image _) ?_
    rintro _ ⟨g,hg,rfl⟩
    have hg' : {k | 1 ≤ k ∧ g ∈ Hk k}.Nonempty := by
      obtain ⟨k,hk,hgk⟩ := mem_iUnion₂.mp hg
      exact ⟨k,hk,hgk⟩
    have hL : 1 ≤ LeastIndex Hk g ∧ g ∈ Hk (LeastIndex Hk g) := Nat.sInf_mem hg'
    have hrad := rad_nn ⟨g,hL.2⟩ (hb _ hL.1) D m
    unfold GeneralizationError
    positivity
  · rw [Real.one_le_sqrt, le_div_iff₀ (by positivity)]
    have ha : 1 ≤ Real.log (3 / δ) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith

lemma transported_risk (D : Measure X) (q : X → Y) (j : Y → X) (hq : Measurable q)
    (c h : X → ℝ) (hc : Measurable (c ∘ j)) (hh : Measurable (h ∘ j))
    (hcj : ∀ x, c (j (q x)) = c x) (hhj : ∀ x, h (j (q x)) = h x) :
    GeneralizationError (Measure.map q D) (c ∘ j) (h ∘ j) = GeneralizationError D c h := by
  unfold GeneralizationError
  rw [Measure.map_apply hq (show MeasurableSet {x | (h ∘ j) x ≠ (c ∘ j) x} from (measurableSet_eq_fun hh hc).compl)]
  simp [preimage, hcj, hhj]

lemma transported_rad (D : Measure X) [IsProbabilityMeasure D]
    (q : X → Y) (j : Y → X) (hq : Measurable q)
    (H : Set (X → ℝ)) (m : ℕ)
    (hR : Measurable (fun S : Fin m → Y => EmpiricalRademacherComplexity H (j ∘ S)))
    (hhj : ∀ h ∈ H, ∀ x, h (j (q x)) = h x) :
    RademacherComplexity (Measure.map q D) ((fun h => h ∘ j) '' H) m =
      RademacherComplexity D H m := by
  let P := fun S : Fin m → X => q ∘ S
  have hP : Measurable P := measurable_pi_lambda _ fun i => hq.comp (measurable_pi_apply i)
  let := Measure.isProbabilityMeasure_map (μ := D) hq.aemeasurable
  have hp : Measure.map P (Measure.pi (fun _ : Fin m => D)) =
      Measure.pi (fun _ : Fin m => Measure.map q D) :=
    Measure.pi_map_pi (fun _ => hq.aemeasurable)
  unfold RademacherComplexity
  simp_rw [rad_image]
  rw [← hp, integral_map hP.aemeasurable hR.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with S
  unfold EmpiricalRademacherComplexity
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg sSup
  apply Set.image_congr
  intro h hh
  simp [P,hhj h hh]

lemma uniform_bound (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hcm : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hb : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hM : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hn : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 3 ≤ m)
    (hR : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - 2 * δ / 3 ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k,
        GeneralizationError D c h ≤ EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          Real.sqrt (Real.log k / m) + Real.sqrt (Real.log (3 / δ) / (2 * m))}).toReal := by
  let A := {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k,
        GeneralizationError D c h ≤ EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          Real.sqrt (Real.log k / m) + Real.sqrt (Real.log (3 / δ) / (2 * m))}
  let μ := Measure.pi (fun _ : Fin m => D)
  let r := toMeasurable μ A
  obtain ⟨Y, mY, q, j, hY, hq, hdesc, hp, hr, hr', hsat⟩ :=
    code_space (m := m) (by omega) hc hcm hb hM hR (measurableSet_toMeasurable μ A)
  let : MeasurableSpace Y := mY
  let : CountablySeparated Y := hY
  let : IsProbabilityMeasure (D.map q) := Measure.isProbabilityMeasure_map hq.aemeasurable
  let H' := fun k => (fun h : X → ℝ => h ∘ j) '' Hk k
  have hcj : Measurable (c ∘ j) := by
    apply hdesc
    rwa [show (c ∘ j) ∘ q = c from funext (fun x => (hp x).1)]
  have hhj : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable (h ∘ j) := by
    intro k hk h hh
    apply hdesc
    rw [show (h ∘ j) ∘ q = h from funext (fun x => (hp x).2 k hk h hh)]
    exact hM k hk h hh
  have hbs : ∀ k, 1 ≤ k → ∀ h ∈ H' k, ∀ x, h x = 1 ∨ h x = -1 := by
    rintro k hk _ ⟨h,hh,rfl⟩ x
    exact hb k hk h hh (j x)
  have hms : ∀ k, 1 ≤ k → ∀ h ∈ H' k, Measurable h := by
    rintro k hk _ ⟨h,hh,rfl⟩
    exact hhj k hk h hh
  have hns : ∀ k, 1 ≤ k → H' k ⊆ H' (k+1) := by
    intro k hk
    exact Set.image_mono (hn k hk)
  have hs : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → Y => EmpiricalRademacherComplexity (H' k) S) := by
    intro k hk
    simp only [H', rad_image]
    exact hr k hk
  have hpush := finite_level_outer_deviation (D.map q) (c ∘ j) (fun y => hc (j y)) hcj H' m hm
    (fun k hk _ => hbs k hk) (fun k hk _ => hms k hk) (fun k hk _ => hns k hk)
    (fun k hk _ => hs k hk) δ hδ hδ1
  let P := fun S : Fin m → X => q ∘ S
  have hP : Measurable P := measurable_pi_lambda _ fun i => hq.comp (measurable_pi_apply i)
  have hpP : Measure.map P μ = Measure.pi (fun _ : Fin m => Measure.map q D) :=
    Measure.pi_map_pi (fun _ => hq.aemeasurable)
  have hrr : (Measure.pi (fun _ : Fin m => Measure.map q D))
      ((fun S : Fin m → Y => j ∘ S) ⁻¹' r) = μ A := by
    rw [← hpP, Measure.map_apply hP hr']
    rw [show P ⁻¹' ((fun S : Fin m → Y => j ∘ S) ⁻¹' r) = r from Set.ext hsat]
    exact measure_toMeasurable A
  change 1 - 2 * δ / 3 ≤ (μ A).toReal
  rw [← hrr]
  refine hpush.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS
  apply subset_toMeasurable μ A
  intro k hk h hh
  by_cases hkm : Real.log k < m
  · have h1 := hS k hk hkm (h ∘ j) ⟨h, hh, rfl⟩
    rw [transported_risk D q j hq c h hcj (hhj k hk h hh)
      (fun x => (hp x).1) (fun x => (hp x).2 k hk h hh),
      show RademacherComplexity (D.map q) (H' k) m = RademacherComplexity D (Hk k) m from
        transported_rad D q j hq _ _ (hr k hk) (fun f hf x => (hp x).2 k hk f hf)] at h1
    exact h1
  · have h1 : GeneralizationError D c h ≤ 1 := measureReal_le_one
    have hm' : 0 < m := by omega
    have hk' : 1 ≤ Real.sqrt (Real.log k / m) := by
      rw [Real.one_le_sqrt, le_div_iff₀ (by positivity), one_mul]
      exact not_lt.mp hkm
    have hrad := rad_nn ⟨h, hh⟩ (hb k hk) D m
    have herr : 0 ≤ EmpiricalError (j ∘ S) c h := by unfold EmpiricalError; positivity
    exact h1.trans ((hk'.trans (le_add_of_nonneg_left (add_nonneg herr hrad))).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

lemma confidence_gap {m : ℕ} (hm : 0 < m) {δ η : ℝ} (hδ : 0 < δ) (hη : δ < η) (hη1 : η < 1) :
    2 * Real.sqrt (Real.log (3 / η) / (2 * m)) < Real.sqrt (2 * Real.log (3 / δ) / m) := by
  have hηp := hδ.trans hη
  have ha : 0 ≤ Real.log (3 / η) := Real.log_nonneg ((le_div_iff₀ hηp).mpr (by linarith))
  have hb : Real.log (3 / η) < Real.log (3 / δ) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_left (by norm_num) hδ hη)
  have hx : 2 * Real.log (3 / η) / m < 2 * Real.log (3 / δ) / m :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hsq : (2 * Real.sqrt (Real.log (3 / η) / (2 * m))) ^ 2 =
      2 * Real.log (3 / η) / m := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hs := Real.sqrt_lt_sqrt (by positivity) hx
  rwa [← hsq, Real.sqrt_sq (by positivity)] at hs

lemma outer_inter {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {E A B : Set Z} {η : ℝ} (hA : 1 - 2 * η / 3 ≤ (μ A).toReal)
    (hmB : MeasurableSet B) (hB : 1 - η / 3 ≤ (μ B).toReal) (h : A ∩ B ⊆ E) :
    1 - η ≤ (μ E).toReal := by
  have h1 := measureReal_union_add_inter (μ := μ) (s := A) hmB
  have h2 : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  have h3 := measureReal_mono (μ := μ) h
  change 1 - η ≤ μ.real E
  change 1 - 2 * η / 3 ≤ μ.real A at hA
  change 1 - η / 3 ≤ μ.real B at hB
  linarith

end SrmQuotient
open SrmQuotient

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        sInf ((fun h => GeneralizationError D c h +
            2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
            Real.sqrt (Real.log (LeastIndex Hk h) / m)) '' (⋃ k ≥ 1, Hk k)) +
        Real.sqrt (2 * Real.log (3 / δ) / m)}).toReal := by 
  let P := fun h => GeneralizationError D c h +
            2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
            Real.sqrt (Real.log (LeastIndex Hk h) / m)
  let V := P '' (⋃ k ≥ 1, Hk k)
  let b := Real.sqrt (2 * Real.log (3 / δ) / m)
  let E := {S : Fin m → X | GeneralizationError D c (hSRM S) ≤ sInf V + b}
  let μ := Measure.pi (fun _ : Fin m => D)
  change 1 - δ ≤ (μ E).toReal
  by_cases hm' : 3 ≤ m
  swap
  · have he : E = univ := Set.eq_univ_of_forall fun S =>
      small_m D c Hk hHk hHne m hm (by exact_mod_cast (show m ≤ 2 by omega)) δ hδ hδ1 _
    rw [he, measure_univ, ENNReal.toReal_one]
    linarith
  by_contra! hbad
  obtain ⟨η,hδη,hη⟩ := exists_between (lt_min hδ1 (show δ < 1 - (μ E).toReal by linarith))
  have hη1 := (lt_min_iff.mp hη).1
  have hη2 := (lt_min_iff.mp hη).2
  have hηp := hδ.trans hδη
  let e := Real.sqrt (Real.log (3 / η) / (2 * m))
  have hgap : 2 * e < b := confidence_gap hm hδ hδη hη1
  obtain ⟨_,⟨g,hg,rfl⟩,hP⟩ := exists_lt_of_csInf_lt (show V.Nonempty from hHne.image P)
    (show sInf V < sInf V + b - 2 * e by linarith)
  have hL : ∀ h : X → ℝ, (∃ k, 1 ≤ k ∧ h ∈ Hk k) →
      1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) := by
    intro h hx
    exact Nat.sInf_mem (s := {k | 1 ≤ k ∧ h ∈ Hk k}) hx
  have hLg := hL g (by obtain ⟨k,hk,hh⟩ := mem_iUnion₂.mp hg; exact ⟨k,hk,hh⟩)
  have hone := single_hypothesis_empirical_upper D c hc hc_meas g
    (hHk _ hLg.1 g hLg.2) (hHk_meas _ hLg.1 g hLg.2) m hm (η/3)
    (by positivity) (by linarith)
  rw [show (1:ℝ) / (η/3) = 3/η by ring] at hone
  have hall := uniform_bound D c hc hc_meas Hk hHk hHk_meas hNested m hm' hHk_sup η hηp hη1
  have hprob : 1 - η ≤ (μ E).toReal := by
    refine outer_inter μ hall hone.1 hone.2 ?_
    rintro S ⟨hs, hgS⟩
    have hLs := hL _ (hSRM_mem S)
    have h1 := hs _ hLs.1 _ hLs.2
    have h2 := hSRM_min S _ hLg.1 _ hLg.2
    have h3 := rad_nn ⟨g, hLg.2⟩ (hHk _ hLg.1) D m
    change GeneralizationError D c (hSRM S) ≤ sInf V + b
    change EmpiricalError S c g ≤ GeneralizationError D c g + e at hgS
    unfold P at hP
    unfold e at hP hgS
    linarith only [h1,h2,h3,hgS,hP]
  linarith
