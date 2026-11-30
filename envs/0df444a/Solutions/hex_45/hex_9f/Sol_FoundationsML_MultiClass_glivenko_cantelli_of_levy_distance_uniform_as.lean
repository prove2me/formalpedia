-- Prove2me | solution 1 for FoundationsML.MultiClass.glivenko_cantelli_of_levy_distance_uniform_as
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:38:23.135172+00:00
-- url     : https://prove2.me/submissions/67d1cbc6-4815-4d53-8f53-88b66d570d61

import Mathlib
import Theorems.hex_8e.hex_79.Thm_FoundationsML_MultiClass_levy_distance_mean_difference_bound

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KPT7BAux

/-- the deterministic inequality (4.6) for one function -/
lemma one_fn {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : S → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 < M) (hfb : ∀ x, |f x| ≤ M)
    (n : ℕ) (hn : 0 < n) (X : Fin n → S) :
    |(1 / (n : ℝ)) * ∑ i, f (X i) - ∫ x, f x ∂P| ≤ (2 * M + 1) *
      sInf {ε : ℝ | 0 < ε ∧ ∀ y,
        (1 / (n : ℝ)) * ((Finset.univ.filter fun i => f (X i) ≤ y).card : ℝ) ≤
          (P {x | f x ≤ y + ε}).toReal + ε ∧
        (P {x | f x ≤ y}).toReal ≤
          (1 / (n : ℝ)) * ((Finset.univ.filter fun i => f (X i) ≤ y + ε).card : ℝ) + ε} := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let μ : Measure ℝ := ((n : ENNReal)⁻¹) • ∑ i, Measure.dirac (f (X i))
  have hnE : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have hμapp : ∀ s : Set ℝ, MeasurableSet s →
      μ s = (n : ENNReal)⁻¹ * ((Finset.univ.filter fun i => f (X i) ∈ s).card : ENNReal) := by
    intro s hs
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.coe_finset_sum, Finset.sum_apply,
      Measure.dirac_apply' _ hs]
    congr 1
    rw [Finset.card_filter]; push_cast
    refine sum_congr rfl fun i _ => ?_
    by_cases h : f (X i) ∈ s <;> simp [Set.indicator, h]
  haveI : IsProbabilityMeasure μ := by
    constructor
    rw [hμapp _ MeasurableSet.univ]
    simp only [Set.mem_univ, Finset.filter_true, card_univ, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel hnE (ENNReal.natCast_ne_top n)
  let ν : Measure ℝ := P.map f
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hμreal : ∀ t, μ.real (Set.Iic t) =
      (1 / (n : ℝ)) * ((Finset.univ.filter fun i => f (X i) ≤ t).card : ℝ) := by
    intro t
    rw [measureReal_def, hμapp _ measurableSet_Iic, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp [Set.mem_Iic]
  have hνreal : ∀ t, ν.real (Set.Iic t) = (P {x | f x ≤ t}).toReal := by
    intro t
    rw [measureReal_def, Measure.map_apply hf measurableSet_Iic]; rfl
  have hμint : ∫ x, x ∂μ = (1 / (n : ℝ)) * ∑ i, f (X i) := by
    simp only [μ]
    rw [integral_smul_measure, integral_finsetSum_measure]
    · simp [integral_dirac, ENNReal.toReal_inv]
    · intro i _; exact integrable_dirac (by simp)
  have hνint : ∫ x, x ∂ν = ∫ x, f x ∂P := by
    exact integral_map hf.aemeasurable aestronglyMeasurable_id
  have hμsupp : μ (Set.Icc (-M) M)ᶜ = 0 := by
    rw [hμapp _ (measurableSet_Icc.compl)]
    have hc : ∀ i, ¬ f (X i) ∈ (Set.Icc (-M) M)ᶜ := fun i => by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_not]; exact abs_le.1 (hfb _)
    simp only [mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact Or.inr fun i _ => hc i
  have hνsupp : ν (Set.Icc (-M) M)ᶜ = 0 := by
    simp only [ν]; rw [Measure.map_apply hf measurableSet_Icc.compl]
    have : f ⁻¹' (Set.Icc (-M) M)ᶜ = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact abs_le.1 (hfb x)
    rw [this, measure_empty]
  have h := FoundationsML.MultiClass.levy_distance_mean_difference_bound μ ν M hM.le hμsupp hνsupp
  simp only [hμreal, hνreal, hμint, hνint] at h
  exact h

end KPT7BAux

open KPT7BAux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (∀ n : ℕ, 0 < n → ∀ X : Fin n → S,
      (⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|) ≤
        (2 * M + 1) * ⨆ j : ι, Lev
          (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
          (fun y => (P {x | F j x ≤ y}).toReal)) ∧
    ((∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0)) →
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n : ℕ => ⨆ j : ι,
          |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P|) atTop (𝓝 0)) := by
  classical
  intro Lev
  have part1 : ∀ n : ℕ, 0 < n → ∀ X : Fin n → S,
      (⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|) ≤
        (2 * M + 1) * ⨆ j : ι, Lev
          (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
          (fun y => (P {x | F j x ≤ y}).toReal) := by
    intro n hn X
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hFn1 : ∀ j y, (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ) ≤ 1 := by
      intro j y
      rw [one_div, inv_mul_le_iff₀ hn', mul_one]
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    have hFn0 : ∀ j y, 0 ≤ (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ) :=
      fun j y => mul_nonneg (by positivity) (Nat.cast_nonneg _)
    have hP1 : ∀ j y, (P {x | F j x ≤ y}).toReal ≤ 1 := fun j y =>
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hLev1 : ∀ j, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal) ≤ 1 := by
      intro j
      refine csInf_le ⟨0, fun x hx => hx.1.le⟩ ⟨one_pos, fun y => ⟨?_, ?_⟩⟩
      · linarith [hFn1 j y, (ENNReal.toReal_nonneg : 0 ≤ (P {x | F j x ≤ y + 1}).toReal)]
      · linarith [hP1 j y, hFn0 j (y + 1)]
    have hbdd : BddAbove (Set.range fun j : ι => Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) := ⟨1, by rintro _ ⟨j, rfl⟩; exact hLev1 j⟩
    refine ciSup_le fun j => ?_
    exact (one_fn P (F j) (hFm j) M hM (hFb j) n hn X).trans
      (mul_le_mul_of_nonneg_left (le_ciSup hbdd j) (by positivity))
  refine ⟨part1, fun h => ?_⟩
  filter_upwards [h] with ω hω
  have hlim : Tendsto (fun n : ℕ => (2 * M + 1) * ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0) := by
    simpa using hω.const_mul (2 * M + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => Real.iSup_nonneg fun j => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact part1 n hn (fun i => ω i)
