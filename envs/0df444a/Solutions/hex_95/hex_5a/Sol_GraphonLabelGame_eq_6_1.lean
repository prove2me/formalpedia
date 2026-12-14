-- Prove2me | solution 1 for GraphonLabelGame.eq_6_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:19:09.38591+00:00
-- url     : https://prove2.me/submissions/74b691a4-3196-471c-8582-1eefbb71c643

import Mathlib
import Definitions.hex_ee.hex_6a.Def_GraphonLabelGame_Kernel

open MeasureTheory ProbabilityTheory Filter Topology Set GraphonLabelGame
open scoped ENNReal NNReal Function

private lemma label_mem_cell {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∃ i : Fin n, u ∈ I n i := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnonneg := mul_nonneg hu.1 hn'.le
  have hlt : ⌊u * n⌋₊ < n := (Nat.floor_lt hnonneg).2 (by
    simpa using mul_lt_mul_of_pos_right hu.2 hn')
  let i : Fin n := ⟨⌊u * n⌋₊, hlt⟩
  have hlo : (i : ℝ) / n ≤ u := (div_le_iff₀ hn').2 (Nat.floor_le hnonneg)
  refine ⟨i, ?_⟩
  unfold I
  split
  · exact ⟨hlo, hu.2.le⟩
  · exact ⟨hlo, (lt_div_iff₀ hn').2 (Nat.lt_floor_add_one (u * n))⟩

private lemma cells_disjoint {n : ℕ} {i j : Fin n} (hij : i < j) :
    Disjoint (I n i) (I n j) := by
  have hstep : i.val + 1 ≤ j.val := hij
  have hnotlast : i.val + 1 ≠ n := (lt_of_le_of_lt hstep j.isLt).ne
  have hsep : ((i : ℝ) + 1) / n ≤ (j : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hstep) (Nat.cast_nonneg n)
  refine Set.disjoint_left.2 fun u hi hj => ?_
  rw [I, if_neg hnotlast] at hi
  have hj' : (j : ℝ) / n ≤ u := by
    unfold I at hj
    split at hj <;> exact hj.1
  exact (hi.2.trans_le hsep).not_ge hj'

theorem solution {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ : PUnif E) (n : ℕ) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin n → Ω → ℝ × E) (hY : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, P.map (Y i) = (n : ℝ≥0∞) • (μ.1 : Measure (ℝ × E)).restrict (I n i ×ˢ univ))
    (h : ℝ × E → ℝ) (hmeas : Measurable h) (hbdd : ∃ C : ℝ, ∀ p, |h p| ≤ C) :
    ∫ p, h p ∂(μ.1 : Measure (ℝ × E)) = (1 / (n : ℝ)) * ∑ i, ∫ ω, h (Y i ω) ∂P := by
  let S : Fin n → Set (ℝ × E) := fun i => I n i ×ˢ univ
  have hs : ∀ i, MeasurableSet (S i) := by
    intro i
    refine MeasurableSet.prod ?_ MeasurableSet.univ
    unfold I
    split
    · exact measurableSet_Icc
    · exact measurableSet_Ico
  have hd : Pairwise (Disjoint on S) := by
    refine (pairwise_disjoint_on S).2 fun i j hij => Set.disjoint_left.2 ?_
    exact fun _ hp hq => Set.disjoint_left.1 (cells_disjoint hij) hp.1 hq.1
  have hlabel : ∀ᵐ u ∂(μ.1 : Measure (ℝ × E)).map Prod.fst, u ∈ Ico (0 : ℝ) 1 := by
    have hfst : (μ.1 : Measure (ℝ × E)).map Prod.fst = lebUnit := μ.2
    rw [hfst, lebUnit, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ico
  have hcover : ∀ᵐ p ∂(μ.1 : Measure (ℝ × E)), p ∈ ⋃ i, S i := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hlabel] with p hp
    obtain ⟨i, hi⟩ := label_mem_cell hn hp
    exact mem_iUnion.2 ⟨i, hi, mem_univ _⟩
  obtain ⟨C, hC⟩ := hbdd
  have hint : Integrable h (μ.1 : Measure (ℝ × E)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hC p)
  rw [integral_eq_setIntegral hcover h, integral_iUnion_fintype hs hd (fun _ => hint.integrableOn),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← integral_map (hY i).aemeasurable hmeas.aestronglyMeasurable, hlaw i,
    integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul, one_div, inv_mul_cancel_left₀ hn']
