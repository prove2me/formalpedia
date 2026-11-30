-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.count_hoeffding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:32:47.764041+00:00
-- url     : https://prove2.me/submissions/8f8c0688-a405-4d45-91c9-3753c99b04da

import Definitions.hex_df.hex_41.Def_SpatialHalfspace_FullLabels_Learning

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal NNReal

namespace GKHAux
open SpatialHalfspace.FullLabels

/-- Hoeffding for i.i.d. coordinates of `infinitePi`, both tails. -/
lemma iid_hoeffding_two_sided {E : Type*} [MeasurableSpace E] (Q : Measure E) [IsProbabilityMeasure Q]
    (g : E → ℝ) (hg : Measurable g) (hg01 : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (Measure.infinitePi fun _ : ℕ => Q)
      {s | a ≤ |∑ i ∈ Finset.range N, (g (s i) - ∫ z, g z ∂Q)|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * a ^ 2 / N)) := by
  set μ := Measure.infinitePi fun _ : ℕ => Q
  set c := ∫ z, g z ∂Q
  have hint : ∀ i, ∫ s, g (s i) ∂μ = c := by
    intro i
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i
    rw [← integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable, hmp.map_eq]
  have hsub : ∀ i, HasSubgaussianMGF (fun s : ℕ → E => g (s i) - c) ((‖(1:ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun s : ℕ → E => g (s i)) (a := 0) (b := 1)
      (hg.comp (measurable_pi_apply i)).aemeasurable (ae_of_all _ fun s => hg01 (s i))
    rwa [hint i] at h
  have hc : ((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    rw [sub_zero, nnnorm_one]; norm_num
  rw [hc] at hsub
  have hind : iIndepFun (fun i (s : ℕ → E) => g (s i) - c) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ z => g z - c) (fun _ => hg.sub_const c)
  have hind' : iIndepFun (fun i (s : ℕ → E) => -(g (s i) - c)) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ z => -(g z - c)) (fun _ => (hg.sub_const c).neg)
  have h1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (c := 1/4) (n := N) (fun i _ => hsub i) ha
  have h2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind' (c := 1/4) (n := N) (fun i _ => (hsub i).neg) ha
  have hexp : Real.exp (-a ^ 2 / (2 * N * ((1/4 : ℝ≥0) : ℝ))) = Real.exp (-2 * a ^ 2 / N) := by
    congr 1; push_cast
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    · field_simp; ring
  rw [hexp] at h1 h2
  have hsplit : {s : ℕ → E | a ≤ |∑ i ∈ Finset.range N, (g (s i) - c)|} ⊆
      {s | a ≤ ∑ i ∈ Finset.range N, (g (s i) - c)} ∪ {s | a ≤ ∑ i ∈ Finset.range N, -(g (s i) - c)} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hs ⊢
    rcases le_abs'.1 hs with h | h
    · right; linarith
    · left; exact h
  calc μ {s | a ≤ |∑ i ∈ Finset.range N, (g (s i) - c)|}
      ≤ μ {s | a ≤ ∑ i ∈ Finset.range N, (g (s i) - c)} +
        μ {s | a ≤ ∑ i ∈ Finset.range N, -(g (s i) - c)} := (measure_mono hsplit).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (μ.real {s | a ≤ ∑ i ∈ Finset.range N, (g (s i) - c)}) +
        ENNReal.ofReal (μ.real {s | a ≤ ∑ i ∈ Finset.range N, -(g (s i) - c)}) := by
      rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-2 * a ^ 2 / N)) + ENNReal.ofReal (Real.exp (-2 * a ^ 2 / N)) :=
      add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-2 * a ^ 2 / N)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end GKHAux

open SpatialHalfspace.FullLabels in
open Classical in
theorem solution {D : ℕ} (Q : Measure (Example D)) [IsProbabilityMeasure Q] (x : Vec D)
    (m : ℝ) (hm : 0 < m) (hmx : Q ({x} ×ˢ Set.univ) = ENNReal.ofReal m) (N : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 < t) :
    iidStream Q {s | t < |(((Finset.range N).filter fun i => s i = (x, true)).card : ℝ) / N / m -
        condProbOne Q x|} ≤ ENNReal.ofReal (2 * Real.exp (-2 * N * (t * m) ^ 2)) := by
  set g : Example D → ℝ := ({(x, true)} : Set (Example D)).indicator (fun _ => (1 : ℝ)) with hgdef
  have hg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
  have hg01 : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z; simp only [hgdef, Set.indicator]; split_ifs <;> norm_num
  have hint : ∫ z, g z ∂Q = Q.real {(x, true)} := by
    rw [hgdef, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one]
  have hη : condProbOne Q x = Q.real {(x, true)} / m := by
    unfold condProbOne; rw [hmx, ENNReal.toReal_ofReal hm.le]; rfl
  have hcount : ∀ s : ℕ → Example D, (((Finset.range N).filter fun i => s i = (x, true)).card : ℝ) =
      ∑ i ∈ Finset.range N, g (s i) := by
    intro s
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hgdef, Set.indicator, Set.mem_singleton_iff]; split_ifs <;> simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {s : ℕ → Example D | t < |(((Finset.range N).filter fun i => s i = (x, true)).card : ℝ) / N / m -
        condProbOne Q x|} ⊆
      {s | N * t * m ≤ |∑ i ∈ Finset.range N, (g (s i) - ∫ z, g z ∂Q)|} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rw [hcount, hη] at hs
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hint]
    set S := ∑ i ∈ Finset.range N, g (s i)
    have e : S / N / m - Q.real {(x, true)} / m = (S - N * Q.real {(x, true)}) / (N * m) := by
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hN' hm), lt_div_iff₀ (mul_pos hN' hm)] at hs
    linarith
  refine (measure_mono hsub).trans ?_
  have h := GKHAux.iid_hoeffding_two_sided Q g hg hg01 N (N * t * m) (by positivity)
  refine h.trans (le_of_eq ?_)
  have : -2 * ((N : ℝ) * t * m) ^ 2 / N = -2 * N * (t * m) ^ 2 := by
    rw [div_eq_iff hN'.ne']; ring
  rw [this]
