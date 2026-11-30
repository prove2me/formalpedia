-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_root_fragment_generalization_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:43:39.420936+00:00
-- url     : https://prove2.me/submissions/de683d46-56b9-494a-8825-f3b16e42dda1

import Mathlib
import Theorems.hex_c2.hex_ac.Thm_FoundationsML_MultiClass_conditional_error_uniform_deviation_bound
import Theorems.hex_89.hex_90.Thm_FoundationsML_MultiClass_predicate_class_relative_reach_bound
import Theorems.hex_dc.hex_e1.Thm_FoundationsML_MultiClass_decision_tree_root_fragment_leaf_combination

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω 𝒵 𝒜 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒜]
    [Countable 𝒯] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m)
    (Z : Fin m → Ω → 𝒵) (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (D : Measure 𝒵) [IsProbabilityMeasure D] (hD : ∀ i, P.map (Z i) = D)
    (pred : 𝒜 → Set 𝒵) (hpred : ∀ A, MeasurableSet (pred A)) (lenA : 𝒜 → ℕ)
    (hksA : Summable (fun A => (2 : ℝ) ^ (-(lenA A : ℝ))))
    (hkA : ∑' A, (2 : ℝ) ^ (-(lenA A : ℝ)) ≤ 1)
    (err : 𝒯 → Set 𝒵) (herr : ∀ T, MeasurableSet (err T)) (lenT : 𝒯 → ℕ)
    (hksT : Summable (fun T => (2 : ℝ) ^ (-(lenT T : ℝ))))
    (hkT : ∑' T, (2 : ℝ) ^ (-(lenT T : ℝ)) ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -- `S A ω = |S_A|`, the number of sample points satisfying the path predicate `A`
    let S : 𝒜 → Ω → ℝ := fun A ω => ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)
    let L : ℝ := Real.log (2 / δ)
    -- a root fragment is a finite set of leaves `v = (A_v, T_v)` whose path predicates partition
    -- the domain; the tree errs exactly on `⋃ v, A_v ∩ err T_v`
    P {ω | ∃ R : Finset (𝒜 × 𝒯),
        (∀ v ∈ R, ∀ w ∈ R, v ≠ w → Disjoint (pred v.1) (pred w.1)) ∧
        (∀ z, ∃ v ∈ R, z ∈ pred v.1) ∧
        (∀ v ∈ R, 0 < S v.1 ω) ∧
        ∑ v ∈ R, S v.1 ω / m * (Real.sqrt (Real.log 2 * lenT v.2 / (2 * S v.1 ω)) +
            (Real.sqrt (2 * Real.log 2) + Real.sqrt (Real.log 2 / 2)) *
              Real.sqrt (lenA v.1 / S v.1 ω) +
            2 * Real.log 2 * (lenA v.1 / S v.1 ω) + 2 * L / S v.1 ω +
            3 / Real.sqrt 2 * Real.sqrt (L / S v.1 ω)) <
          D.real (⋃ v ∈ R, pred v.1 ∩ err v.2) -
            (1 / (m : ℝ)) * ∑ i, (⋃ v ∈ R, pred v.1 ∩ err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω)} ≤
      ENNReal.ofReal δ := by
  intro S L
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hLeq : Real.log (1 / (δ / 2)) = L := by
    congr 1; field_simp
  have h4 := FoundationsML.MultiClass.conditional_error_uniform_deviation_bound P m Z hZ hind D hD
    pred hpred lenA hksA hkA err herr lenT hksT hkT (δ / 2) (by positivity) (by linarith)
  have h8 := FoundationsML.MultiClass.predicate_class_relative_reach_bound P m hm Z hZ hind D hD
    pred hpred lenA hksA hkA (δ / 2) (by positivity) (by linarith)
  rw [hLeq] at h4 h8
  have comb : ∀ {U V W : Set Ω} {a b : ENNReal}, W ⊆ U ∪ V → P U ≤ a → P V ≤ b → P W ≤ a + b :=
    fun hW hU hV => (measure_mono hW).trans ((measure_union_le _ _).trans (add_le_add hU hV))
  refine (comb ?_ h4 h8).trans_eq ?_
  swap
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  intro ω ⟨R, hdisj, _hcov, hpos, hfail⟩
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨n4, n8⟩ := hnot
  have h4' : ∀ A T, 0 < S A ω →
      D.real (pred A ∩ err T) / D.real (pred A) -
        (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) *
          (err T).indicator (fun _ => (1 : ℝ)) (Z i ω)) / S A ω ≤
      Real.sqrt (((lenA A + lenT T) * Real.log 2 + L) / (2 * S A ω)) := by
    intro A T hA
    by_contra h
    exact n4 ⟨A, T, hA, by push Not at h; simp only [S] at h ⊢; linarith⟩
  have h8' : ∀ A, 0 < S A ω →
      D.real (pred A) - S A ω / m ≤ S A ω / m *
        (Real.sqrt (2 * (lenA A * Real.log 2 + L) / S A ω) +
          2 * (lenA A * Real.log 2 + L) / S A ω) := by
    intro A hA
    by_contra h
    exact n8 ⟨A, hA, by push Not at h; exact h⟩
  -- apply the combination step
  have key := (FoundationsML.MultiClass.decision_tree_root_fragment_leaf_combination R (m : ℝ) L
    hm' hL (fun v => S v.1 ω) (fun v => (lenA v.1 : ℝ)) (fun v => (lenT v.2 : ℝ))
    (fun v => D.real (pred v.1)) (fun v => D.real (pred v.1 ∩ err v.2) / D.real (pred v.1))
    (fun v => S v.1 ω / m)
    (fun v => (∑ i, (pred v.1).indicator (fun _ => (1 : ℝ)) (Z i ω) *
      (err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω)) / S v.1 ω)
    (fun v hv => hpos v hv) (fun v _ => by positivity) (fun v _ => by positivity)
    (fun v _ => rfl)
    (fun v _ => div_nonneg measureReal_nonneg measureReal_nonneg)
    (fun v _ => div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left) measureReal_nonneg)
    (fun v hv => h4' v.1 v.2 (hpos v hv)) (fun v hv => h8' v.1 (hpos v hv))).1
  -- identify the two sums
  have hpd : (↑R : Set (𝒜 × 𝒯)).PairwiseDisjoint (fun v => pred v.1 ∩ err v.2) := by
    intro v hv w hw hvw
    exact (hdisj v hv w hw hvw).mono Set.inter_subset_left Set.inter_subset_left
  have hpq : ∑ v ∈ R, D.real (pred v.1) * (D.real (pred v.1 ∩ err v.2) / D.real (pred v.1)) =
      D.real (⋃ v ∈ R, pred v.1 ∩ err v.2) := by
    rw [measureReal_biUnion_finset hpd (fun v _ => (hpred v.1).inter (herr v.2))
      (fun v _ => measure_ne_top _ _)]
    refine sum_congr rfl fun v _ => ?_
    by_cases h0 : D.real (pred v.1) = 0
    · have : D.real (pred v.1 ∩ err v.2) = 0 :=
        le_antisymm (h0 ▸ measureReal_mono Set.inter_subset_left) measureReal_nonneg
      rw [h0, this]; simp
    · field_simp
  have hphq : ∑ v ∈ R, S v.1 ω / m * ((∑ i, (pred v.1).indicator (fun _ => (1 : ℝ)) (Z i ω) *
      (err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω)) / S v.1 ω) =
      (1 / (m : ℝ)) * ∑ i, (⋃ v ∈ R, pred v.1 ∩ err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω) := by
    have e1 : ∀ v ∈ R, S v.1 ω / m * ((∑ i, (pred v.1).indicator (fun _ => (1 : ℝ)) (Z i ω) *
        (err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω)) / S v.1 ω) =
        (1 / (m : ℝ)) * ∑ i, (pred v.1 ∩ err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω) := by
      intro v hv
      have hs := (hpos v hv).ne'
      have e : ∀ i, (pred v.1).indicator (fun _ => (1 : ℝ)) (Z i ω) *
          (err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω) =
          (pred v.1 ∩ err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω) := by
        intro i
        by_cases h1 : Z i ω ∈ pred v.1 <;> by_cases h2 : Z i ω ∈ err v.2 <;>
          simp [Set.indicator, h1, h2]
      simp_rw [e]
      field_simp
    rw [sum_congr rfl e1, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.indicator_biUnion R _ hpd]
  simp only at key
  rw [hpq, hphq] at key
  linarith
