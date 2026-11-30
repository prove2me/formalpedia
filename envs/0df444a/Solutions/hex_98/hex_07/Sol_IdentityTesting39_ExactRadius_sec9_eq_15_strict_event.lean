-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec9_eq_15_strict_event
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:57:19.570369+00:00
-- url     : https://prove2.me/submissions/27837af9-65c8-45d2-b99d-fd4e2052101d

import Theorems.hex_0b.hex_47.Thm_IdentityTesting39_ExactRadius_lemma_8_1
import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory IdentityTesting39.ExactRadius
open scoped BigOperators ENNReal

namespace Sec9B

noncomputable def kap (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma kap_prob (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (kap p) := by
  constructor
  simp only [kap, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp

lemma int_kap (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂kap p = p * f true + (1 - p) * f false := by
  rw [kap, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp [smul_eq_mul]

lemma var_kap (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    Var[f; kap p] = p * (1 - p) * (f true - f false)^2 := by
  rw [variance_eq_integral (Measurable.of_discrete.aemeasurable), int_kap p h0 h1,
    int_kap p h0 h1]
  ring

lemma bern_eq {ι : Type} [Fintype ι] (π : ι → ℝ) :
    bernoulliProduct π = Measure.pi (fun i => kap (π i)) := rfl

/-- Integral of a coordinatewise sum under the product law. -/
lemma int_sum_pi {ι : Type} [Fintype ι] (π : ι → ℝ) (h0 : ∀ i, 0 ≤ π i) (h1 : ∀ i, π i ≤ 1)
    (X : ι → Bool → ℝ) :
    ∫ s, ∑ i, X i (s i) ∂bernoulliProduct π = ∑ i, (π i * X i true + (1 - π i) * X i false) := by
  haveI := fun i => kap_prob (π i) (h0 i) (h1 i)
  rw [bern_eq, integral_finset_sum _ (fun i _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← int_kap (π i) (h0 i) (h1 i)]
  have hm := (measurePreserving_eval (fun i => kap (π i)) i)
  rw [← hm.map_eq, integral_map (measurable_pi_apply i).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]

lemma var_sum {ι : Type} [Fintype ι] (π : ι → ℝ) (h0 : ∀ i, 0 ≤ π i) (h1 : ∀ i, π i ≤ 1)
    (X : ι → Bool → ℝ) :
    Var[fun s => ∑ i, X i (s i); bernoulliProduct π] =
      ∑ i, π i * (1 - π i) * (X i true - X i false)^2 := by
  haveI := fun i => kap_prob (π i) (h0 i) (h1 i)
  have := variance_sum_pi (μ := fun i => kap (π i)) (X := X) (fun i => MemLp.of_discrete)
  rw [bern_eq]
  have hfun : (fun s : ι → Bool => ∑ i, X i (s i)) = ∑ i, fun s : ι → Bool => X i (s i) := by
    ext s; simp [Finset.sum_apply]
  rw [hfun, this]
  exact Finset.sum_congr rfl fun i _ => var_kap (π i) (h0 i) (h1 i) (X i)

end Sec9B

open Sec9B in
theorem solution {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ)
    (ℓ u π : ι → ℝ) (hprep : PreparedLaws q ε ℓ u π)
    (hnondeg : ∃ i, ℓ i < q i ∧ π i < 1) :
    ENNReal.ofReal (1/152 : ℝ) ≤
      bernoulliProduct π {s | ε < totalDeficit q (twoPointDraw ℓ u s)} := by
  classical
  have hpi0 : ∀ i, 0 ≤ π i := fun i => by have := (hprep.1 i).2.2.2.1; linarith
  have hpi1 : ∀ i, π i ≤ 1 := fun i => (hprep.1 i).2.2.2.2.1
  haveI hk := fun i => kap_prob (π i) (hpi0 i) (hpi1 i)
  have hρ : IsProbabilityMeasure (bernoulliProduct π) := by rw [bern_eq]; infer_instance
  set ρ := bernoulliProduct π with hρdef
  let J := {i : ι // ℓ i < q i}
  let ind : Bool → ℝ := fun b => if b then 1 else 0
  let B : J → (ι → Bool) → ℝ := fun j s => ind (s j.1)
  let a : J → ℝ := fun j => q j.1 - ℓ j.1
  let p : J → ℝ := fun j => π j.1
  -- sums over J equal sums over ι
  have hsumJ : ∀ g : ι → ℝ, (∀ i, ¬ ℓ i < q i → g i = 0) → ∑ j : J, g j.1 = ∑ i, g i := by
    intro g hg
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => ℓ i < q i)) (by simp) g]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hg i (by simpa using hi))
  have hlq : ∀ i, ¬ ℓ i < q i → q i - ℓ i = 0 := fun i hi => by
    have := (hprep.1 i).2.1; push_neg at hi; linarith
  have hZ : ∀ s, (∑ j, a j * B j s) = ∑ i, (q i - ℓ i) * ind (s i) := by
    intro s
    exact hsumJ (fun i => (q i - ℓ i) * ind (s i)) (fun i hi => by rw [hlq i hi, zero_mul])
  have hmean : ∑ j, a j * p j = ε := by
    rw [hsumJ (fun i => (q i - ℓ i) * π i) (fun i hi => by rw [hlq i hi, zero_mul]), ← hprep.2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hD : ∀ s, totalDeficit q (twoPointDraw ℓ u s) = ∑ i, (q i - ℓ i) * ind (s i) := by
    intro s
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1, h2, h3, -⟩ := hprep.1 i
    simp only [twoPointDraw, ind]
    cases s i
    · simp only [Bool.false_eq_true, if_false, mul_zero]; exact max_eq_right (by linarith)
    · simp only [if_true, mul_one]; exact max_eq_left (by linarith)
  -- independence
  have hindι : iIndepFun (fun i (s : ι → Bool) => ind (s i)) ρ := by
    rw [hρdef, bern_eq]
    exact iIndepFun_pi (X := fun _ => ind) (fun i => Measurable.of_discrete.aemeasurable)
  have hind : iIndepFun B ρ := hindι.precomp Subtype.val_injective
  -- the probability of a coordinate
  have hprob : ∀ i, (ρ {s | ind (s i) = 1}).toReal = π i := by
    intro i
    have hset : {s : ι → Bool | ind (s i) = 1} = (fun s => s i) ⁻¹' {true} := by
      ext s; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, ind]
      cases s i <;> simp
    rw [hset, hρdef, bern_eq, (measurePreserving_eval (fun i => kap (π i)) i).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet]
    simp [kap, ENNReal.toReal_ofReal (hpi0 i)]
  -- variance
  have hvar : 0 < variance (fun s => ∑ j, a j * B j s) ρ := by
    have hfun : (fun s => ∑ j, a j * B j s) = fun s : ι → Bool => ∑ i, (fun i b => (q i - ℓ i) * ind b) i (s i) := by
      ext s; exact hZ s
    rw [hfun, hρdef, var_sum π hpi0 hpi1 (fun i b => (q i - ℓ i) * ind b)]
    obtain ⟨i0, hi0, hπ0⟩ := hnondeg
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => π i * (1 - π i) *
      ((q i - ℓ i) * ind true - (q i - ℓ i) * ind false)^2) (fun i _ => ?_) (Finset.mem_univ i0))
    · simp only [ind, if_true, Bool.false_eq_true, if_false, mul_one, mul_zero, sub_zero]
      have := (hprep.1 i0).2.2.2.1
      have : 0 < q i0 - ℓ i0 := by linarith
      have : 0 < 1 - π i0 := by linarith
      positivity
    · have := hpi0 i; have := hpi1 i
      have : 0 ≤ 1 - π i := by linarith
      positivity
  have h81 := (lemma_8_1 ρ B p a (fun j => Measurable.of_discrete)
    (fun j => Filter.Eventually.of_forall fun s => by
      simp only [B, ind]; cases s j.1 <;> simp)
    (fun j => hprob j.1) hind (fun j => by simp only [a]; linarith [j.2]) hvar).2
    (fun j => by simp only [p]; have := (hprep.1 j.1).2.2.2.1; linarith)
  refine h81.trans (measure_mono fun s hs => ?_)
  simp only [Set.mem_setOf_eq] at hs ⊢
  rw [hmean, hZ] at hs
  rw [hD]; exact hs
