-- Prove2me | solution 1 for HADA.refWeights
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:45:24.022128+00:00
-- url     : https://prove2.me/submissions/1eb107e4-04f2-4830-baa0-0cd32a2527c5

import Mathlib
import Definitions.hex_f3.hex_66.Def_IsRandomnessNecessaryADA_Plain_Protocol
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_b7.hex_61.Def_NondualOpt_cappedSimplex
import Definitions.hex_8b.hex_54.Def_HierADA_penalty
import Theorems.hex_80.hex_8d.Thm_HierADA_lemma_3_1
set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
theorem refWeights {U 𝒯 : Type} [Fintype U] [Countable 𝒯] [MeasurableSpace 𝒯]
    [MeasurableSingletonClass 𝒯] (D : PMF U) (r k : ℕ) (ε α ξ δ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : δ ≤ α * ξ / 64)
    (hr : 1024 / α ^ 2 * Real.log (8 * ((k : ℝ) + 1) / ξ) ≤ r)
    (M : (Fin r → U) → Measure 𝒯) (hMp : ∀ s, IsProbabilityMeasure (M s))
    (hM : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors M ε δ)
    (f : Fin k → 𝒯 → StatisticalQuery U) :
    ∑ s, iid D r s * M s {T | ¬ ∃ u ∈ NondualOpt.cappedSimplex r 8, HierADA.penalty r u ≤ ε ^ 2 ∧
        ∀ t : Fin k, |∑ i, u i * (f t T (s i) : ℝ) - populationMean D (f t T)| ≤ α} ≤
      ENNReal.ofReal ξ := by
  classical
  have hξ2 : (0 : ENNReal) < ENNReal.ofReal (ξ / 2) := ENNReal.ofReal_pos.2 (by linarith)
  let pm : (Fin r → U) → PMF 𝒯 := fun s => @Measure.toPMF 𝒯 _ _ _ (M s) (hMp s)
  have hpm : ∀ s, (pm s).toMeasure = M s := fun s => @Measure.toPMF_toMeasure 𝒯 _ _ _ (M s) (hMp s)
  have hmeas : ∀ A : Set 𝒯, MeasurableSet A := fun A => Set.Countable.measurableSet (Set.to_countable A)
  have hev : ∀ s : Fin r → U, ∀ᶠ F : Finset 𝒯 in Filter.atTop,
      ∑' b : {x // x ∉ F}, pm s b ≤ ENNReal.ofReal (ξ / 2) := by
    intro s
    have h1 : ∑' x, pm s x ≠ ⊤ := by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
    exact (ENNReal.tendsto_tsum_compl_atTop_zero h1).eventually (ge_mem_nhds hξ2)
  obtain ⟨F, hF⟩ := (Filter.eventually_all.2 hev).exists
  have hFc : ∀ s, M s {T | T ∉ F} ≤ ENNReal.ofReal (ξ / 2) := by
    intro s
    rw [← hpm s, PMF.toMeasure_apply _ (hmeas _), ← tsum_subtype]
    exact hF s
  let _ : MeasurableSpace (Option F) := ⊤
  have : MeasurableSingletonClass (Option F) := ⟨fun _ => trivial⟩
  let proj : 𝒯 → Option F := fun T => if h : T ∈ F then some ⟨T, h⟩ else none
  have hproj : Measurable proj := fun A _ => hmeas _
  let M' : (Fin r → U) → PMF (Option F) := fun s => (pm s).map proj
  have hM'm : ∀ s (A : Set (Option F)), (M' s).toMeasure A = M s (proj ⁻¹' A) := by
    intro s A
    rw [PMF.toMeasure_map_apply proj (pm s) A hproj trivial, hpm s]
  have hM' : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors
      (fun s => (M' s).toMeasure) ε δ := by
    intro x x' hxx A _
    simp only [hM'm]
    exact hM x x' hxx _ (hmeas _)
  let f' : Fin k → Option F → StatisticalQuery U := fun t o =>
    match o with
    | some T => f t T.1
    | none => fun _ => ⟨0, by norm_num⟩
  have hr' : 1024 / α ^ 2 * Real.log (4 * ((k : ℝ) + 1) / (ξ / 2)) ≤ r := by
    have : 4 * ((k : ℝ) + 1) / (ξ / 2) = 8 * ((k : ℝ) + 1) / ξ := by field_simp; ring
    rw [this]; exact hr
  have L := HierADA.lemma_3_1 D r k ε α (ξ / 2) δ hε0 hε1 hα0 hα1 (by linarith) (by linarith)
    hδ0 hδ1 (by linarith) hr' M' hM' f'
  rw [PMF.toOuterMeasure_bind_apply] at L
  simp only [PMF.toOuterMeasure_map_apply] at L
  rw [tsum_fintype] at L
  set X' : (Fin r → U) → Set (Option F) := fun s => (fun T => (s, T)) ⁻¹'
    {x : (Fin r → U) × Option F | ¬ ∃ u ∈ NondualOpt.cappedSimplex r 8, HierADA.penalty r u ≤ ε ^ 2 ∧
      ∀ t : Fin k, |∑ i, u i * (f' t x.2 (x.1 i) : ℝ) - populationMean D (f' t x.2)| ≤ α} with hX'
  have hstep : ∀ s, M s {T | ¬ ∃ u ∈ NondualOpt.cappedSimplex r 8, HierADA.penalty r u ≤ ε ^ 2 ∧
        ∀ t : Fin k, |∑ i, u i * (f t T (s i) : ℝ) - populationMean D (f t T)| ≤ α} ≤
      (M' s).toOuterMeasure (X' s) + ENNReal.ofReal (ξ / 2) := by
    intro s
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (M' s) (s := X' s) (MeasurableSpace.measurableSet_top), hM'm]
    refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _) (add_le_add le_rfl (hFc s)))
    intro T hT
    by_cases h : T ∈ F
    · left
      simp only [Set.mem_preimage, hX', Set.mem_ofPred_eq, proj, h, dif_pos, f']
      exact hT
    · right; exact h
  calc ∑ s, iid D r s * M s _ ≤ ∑ s, iid D r s * ((M' s).toOuterMeasure (X' s) + ENNReal.ofReal (ξ / 2)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_right (hstep s) _
    _ = ∑ s, iid D r s * (M' s).toOuterMeasure (X' s) + (∑ s, iid D r s) * ENNReal.ofReal (ξ / 2) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ENNReal.ofReal (ξ / 2) + 1 * ENNReal.ofReal (ξ / 2) := by
        refine add_le_add L (mul_le_mul_left ?_ _)
        rw [← (iid D r).tsum_coe, tsum_fintype]
    _ = ENNReal.ofReal ξ := by
        rw [one_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
theorem anchor_uniform (r : ℕ) (hr : 1 ≤ r) (τ : ℝ) (hτ : 0 < τ) (u : Fin r → ℝ)
    (hu : u ∈ NondualOpt.cappedSimplex r 8) (hR : HierADA.penalty r u ≤ (τ / 512) ^ 2)
    (v : Fin r → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (m : ℝ)
    (h : |∑ i, u i * v i - m| ≤ τ / 64) :
    |∑ i, (1 / (r : ℝ)) * v i - m| ≤ τ / 32 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsu : ∑ i, u i = 1 := hu.2
  have key : ∑ i, (1 / (r : ℝ)) * v i - ∑ i, u i * v i =
      ∑ i, (1 / (r : ℝ) - u i) * (v i - 1 / 2) := by
    have e : ∀ i, (1 / (r : ℝ) - u i) * (v i - 1 / 2) =
        (1 / (r : ℝ)) * v i - u i * v i - (1 / 2) * (1 / (r : ℝ)) + (1 / 2) * u i := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, hsu, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hpen : ∑ i, (u i - 1 / (r : ℝ)) ^ 2 ≤ 2 * (τ / 512) ^ 2 / r := by
    unfold HierADA.penalty at hR
    rw [le_div_iff₀ hr0]
    nlinarith
  have hw : ∑ i, (v i - 1 / 2) ^ 2 ≤ (r : ℝ) / 4 := by
    have : ∀ i, (v i - 1 / 2) ^ 2 ≤ 1 / 4 := fun i => by nlinarith [hv i]
    calc ∑ i, (v i - 1 / 2) ^ 2 ≤ ∑ _i : Fin r, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => this i
      _ = (r : ℝ) / 4 := by simp; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => 1 / (r : ℝ) - u i)
    (fun i => v i - 1 / 2)
  have hsq : ∑ i, (1 / (r : ℝ) - u i) ^ 2 = ∑ i, (u i - 1 / (r : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hsq] at hcs
  have hb : (∑ i, (1 / (r : ℝ) - u i) * (v i - 1 / 2)) ^ 2 ≤ (τ / 512) ^ 2 := by
    calc _ ≤ _ := hcs
      _ ≤ (2 * (τ / 512) ^ 2 / r) * (r / 4) :=
          mul_le_mul hpen hw (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
      _ = (τ / 512) ^ 2 / 2 := by field_simp; ring
      _ ≤ (τ / 512) ^ 2 := by nlinarith [sq_nonneg (τ / 512)]
  have hab := abs_le_of_sq_le_sq' hb (by positivity)
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [hab.1, hab.2, key]
end HADA

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution {U 𝒯 : Type} [Fintype U] [Countable 𝒯] [MeasurableSpace 𝒯]
    [MeasurableSingletonClass 𝒯] (D : PMF U) (r k : ℕ) (ε α ξ δ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : δ ≤ α * ξ / 64)
    (hr : 1024 / α ^ 2 * Real.log (8 * ((k : ℝ) + 1) / ξ) ≤ r)
    (M : (Fin r → U) → Measure 𝒯) (hMp : ∀ s, IsProbabilityMeasure (M s))
    (hM : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors M ε δ)
    (f : Fin k → 𝒯 → StatisticalQuery U) :
    ∑ s, iid D r s * M s {T | ¬ ∃ u ∈ NondualOpt.cappedSimplex r 8, HierADA.penalty r u ≤ ε ^ 2 ∧
        ∀ t : Fin k, |∑ i, u i * (f t T (s i) : ℝ) - populationMean D (f t T)| ≤ α} ≤
      ENNReal.ofReal ξ := @HADA.refWeights U 𝒯 _ _ _ _ D r k ε α ξ δ hε0 hε1 hα0 hα1 hξ0 hξ1 hδ0 hδ1 hδ hr M hMp hM f
