-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_sampleMean_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:09:23.388168+00:00
-- url     : https://prove2.me/submissions/3099de58-aef6-49b1-a75f-66d94a51832d

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- The first `m` samples of one system have the product law `F x ^ m`. -/
lemma cr5_block_law {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x : Fin M) (m : ℕ) :
    P.map (fun ω (i : Fin m) => W x i ω) = Measure.pi (fun _ : Fin m => F x) := by
  have hinj : Function.Injective (fun i : Fin m => (x, (i : ℕ))) := by
    intro i j h
    exact Fin.ext (Prod.ext_iff.mp h).2
  have hind : iIndepFun (fun (i : Fin m) => W x i) P := hW.indep.precomp hinj
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin m => (hW.meas x (i : ℕ)).aemeasurable)).mp hind
  rw [h2]
  congr 1
  funext i
  exact hW.law x i

lemma cr5_block_prob {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x : Fin M) (m : ℕ) (u δ : ℝ) :
    P {ω | |(∑ k ∈ Finset.range m, W x k ω) / m - u| < δ} =
      (Measure.pi fun _ : Fin m => F x) {z | |(∑ i, z i) / m - u| < δ} := by
  have hmeas : Measurable (fun ω (i : Fin m) => W x i ω) :=
    measurable_pi_lambda _ fun i => hW.meas x i
  rw [← cr5_block_law P F W hW x m, Measure.map_apply hmeas
    (measurableSet_lt (by fun_prop) measurable_const)]
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  rw [Fin.sum_univ_eq_sum_range (fun k => W x k ω) m]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (m₁ m₂ : ℕ) (u u' δ : ℝ)
    (huu : u + 2 * δ ≤ u') :
    (Measure.pi fun _ : Fin m₁ => F x) {z | |(∑ i, z i) / m₁ - u| < δ} *
        (Measure.pi fun _ : Fin m₂ => F y) {z | |(∑ i, z i) / m₂ - u'| < δ} ≤
      P {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤
        (∑ k ∈ Finset.range m₂, W y k ω) / m₂} := by
  rw [← cr5_block_prob P F W hW x m₁ u δ, ← cr5_block_prob P F W hW y m₂ u' δ]
  set S : Finset (Fin M × ℕ) := (Finset.range m₁).map ⟨fun k => (x, k), fun a b h => (Prod.ext_iff.mp h).2⟩
  set T : Finset (Fin M × ℕ) := (Finset.range m₂).map ⟨fun k => (y, k), fun a b h => (Prod.ext_iff.mp h).2⟩
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_map] at hpS hpT
    obtain ⟨a, -, rfl⟩ := hpS
    obtain ⟨b, -, hb⟩ := hpT
    exact hxy (Prod.ext_iff.mp hb).1.symm
  have hmeas : ∀ p : Fin M × ℕ, Measurable (fun ω => W p.1 p.2 ω) := fun p => hW.meas p.1 p.2
  have hind := hW.indep.indepFun_finset S T hST hmeas
  have hsumS : ∀ ω, ∑ i : S, W i.1.1 i.1.2 ω = ∑ k ∈ Finset.range m₁, W x k ω := by
    intro ω
    rw [Finset.sum_coe_sort S (fun p => W p.1 p.2 ω), Finset.sum_map]
    rfl
  have hsumT : ∀ ω, ∑ i : T, W i.1.1 i.1.2 ω = ∑ k ∈ Finset.range m₂, W y k ω := by
    intro ω
    rw [Finset.sum_coe_sort T (fun p => W p.1 p.2 ω), Finset.sum_map]
    rfl
  set EA : Set (S → ℝ) := {v | |(∑ i, v i) / m₁ - u| < δ}
  set EB : Set (T → ℝ) := {v | |(∑ i, v i) / m₂ - u'| < δ}
  have hEA : MeasurableSet EA := measurableSet_lt (by fun_prop) measurable_const
  have hEB : MeasurableSet EB := measurableSet_lt (by fun_prop) measurable_const
  have hA : {ω | |(∑ k ∈ Finset.range m₁, W x k ω) / m₁ - u| < δ} =
      (fun ω (i : S) => W i.1.1 i.1.2 ω) ⁻¹' EA := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, EA, hsumS]
  have hB : {ω | |(∑ k ∈ Finset.range m₂, W y k ω) / m₂ - u'| < δ} =
      (fun ω (i : T) => W i.1.1 i.1.2 ω) ⁻¹' EB := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, EB, hsumT]
  rw [hA, hB, ← hind.measure_inter_preimage_eq_mul _ _ hEA hEB, ← hA, ← hB]
  refine measure_mono ?_
  rintro ω ⟨h1, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2 ⊢
  have a1 := (abs_lt.mp h1).2
  have a2 := (abs_lt.mp h2).1
  linarith


