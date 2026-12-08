-- Prove2me | solution 1 for BOLDSelect.Balance.bold_same_order_bernoulli_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:45:28.115898+00:00
-- url     : https://prove2.me/submissions/e6d55949-4b35-4dcb-9d43-dffb9ea27d90

import Theorems.hex_c6.hex_de.Thm_BOLDSelect_Balance_bold_same_order_of_consistent_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma ba_mean (p : ℝ) (hp : 0 < p ∧ p < 1) :
    Integrable id (ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac (1 : ℝ)) ∧
      ∫ t, t ∂(ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac (1 : ℝ)) = p := by
  have hc : max 0 (min 1 p) = p := by rw [min_eq_right hp.2.le]; exact max_eq_right hp.1.le
  rw [hc]
  have i0 : Integrable id (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i1 : Integrable id (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨i0.add_measure i1, ?_⟩
  change ∫ t, id t ∂_ = p
  rw [integral_add_measure i0 i1, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (by linarith [hp.2]), ENNReal.toReal_ofReal hp.1.le]
  simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, (∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop) →
      ∀ x y : Fin M, limsup (fun n => (sampleCount (fun m => X m ω) n x : ℝ≥0∞) /
        (sampleCount (fun m => X m ω) n y : ℝ≥0∞)) atTop < ⊤ := by
  have hlaw : ∀ x, Integrable id (Fam x (μ x)) ∧ ∫ t, t ∂(Fam x (μ x)) = μ x := by
    intro x
    rw [hFam]
    exact ba_mean (μ x) (hμpos x)
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0]; exact (hlaw x).1
      exact (integrable_map_measure aestronglyMeasurable_id
        (hW.meas x 0).aemeasurable).1 h1
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) (fun k => W x k)) := by
      intro i j hij
      have := hW.indep.indepFun (i := (x, i)) (j := (x, j)) (by simpa using hij)
      exact this
    have hident : ∀ i, IdentDistrib (W x i) (W x 0) P P := fun i =>
      { aemeasurable_fst := (hW.meas x i).aemeasurable
        aemeasurable_snd := (hW.meas x 0).aemeasurable
        map_eq := by rw [hW.law x i, hW.law x 0] }
    have hmean : P[W x 0] = μ x := by
      have : ∫ ω, W x 0 ω ∂P = ∫ t, t ∂(P.map (W x 0)) := by
        exact (integral_map (f := fun t : ℝ => t) (hW.meas x 0).aemeasurable
          aestronglyMeasurable_id).symm
      rw [this, hW.law x 0]
      exact (hlaw x).2
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  filter_upwards [hslln] with ω h2 hcons
  exact bold_same_order_of_consistent_bernoulli hM Fam hFam μ hμ hμpos (fun x k => W x k ω) h2 θ0
    (fun n => X n ω) (hX ω) hcons
