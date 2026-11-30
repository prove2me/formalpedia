-- Prove2me | solution 1 for ConformalCovariateShift.independent_weighted_exchangeable
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:37:53.32104+00:00
-- url     : https://prove2.me/submissions/cb568e6d-4fa2-4d66-aa58-b54ef8bec3a3

import Mathlib
import Definitions.hex_fc.hex_a2.Def_ConformalCovariateShift_Basic

open MeasureTheory ProbabilityTheory

namespace ConformalCovariateShift

theorem _root_.solution {Omega E : Type*} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] {n : ℕ} (Z : Fin (n + 1) → Omega → E)
    (Pm : Fin (n + 1) → Measure E) (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (hlaw : ∀ i, Measure.map (Z i) P = Pm i) (hac : ∀ i, Pm i ≪ Pm 0) :
    IsWeightedExchangeable P Z
      (fun i z => if i = 0 then 1 else ((Pm i).rnDeriv (Pm 0) z).toReal) := by
  classical
  letI hprob (i) : IsProbabilityMeasure (Pm i) := by rw [← hlaw i]; exact Measure.isProbabilityMeasure_map (hZm i).aemeasurable
  let μ := fun _ : Fin (n+1) => Pm 0
  let w := fun (i : Fin (n+1)) (x : E) => if i = 0 then (1:ℝ) else ((Pm i).rnDeriv (Pm 0) x).toReal
  have hm (i) : Measurable (w i) := by
    by_cases hi : i = 0 <;> simp [w, hi] <;> fun_prop
  let D := fun i x => ENNReal.ofReal (w i x)
  have hD (i) : Measurable (D i) := (hm i).ennreal_ofReal
  have hμ (i) : (Pm 0).withDensity (D i) = Pm i := by
    by_cases hi : i = 0
    · subst i; simp [D,w]
    · rw [← Measure.withDensity_rnDeriv_eq _ _ (hac i)]
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top (Pm i) (Pm 0)] with x hx
      simp [D,w,hi,ENNReal.ofReal_toReal hx.ne]
  refine ⟨hZm, hm, ?_, Measure.pi μ, fun z => ∏ i, D i (z i), fun _ => 1, ?_, ?_, ?_, by simp [D,w], by simp⟩
  · intro i x; dsimp [w]; split <;> positivity
  · intro σ
    convert (measurePreserving_piCongrLeft (α := fun _ => E) μ σ.symm).map_eq using 2
    ext z i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => E) σ.symm z (σ i)).symm
  · exact Finset.measurable_prod _ fun i _ => (hD i).comp (measurable_pi_apply i)
  · rw [hind.map_fun_eq_pi_map (fun i => (hZm i).aemeasurable)]
    simp_rw [hlaw]
    apply Measure.pi_eq
    intro s hs
    let G := fun i => (s i).indicator (D i)
    have hG (i) : Measurable (G i) := (hD i).indicator (hs i)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hindic (z : Fin (n+1) → E) :
        (Set.univ.pi s).indicator (fun y => ∏ i, D i (y i)) z = ∏ i, G i (z i) := by
      by_cases hz : ∀ i, z i ∈ s i
      · simp [G, Set.mem_pi, hz]
      · obtain ⟨j,hj⟩ := not_forall.mp hz
        rw [Set.indicator_of_notMem (by simpa [Set.mem_pi] using hz)]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
    simp_rw [hindic]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi (μ := μ) (fun i => (hG i).aemeasurable))
      (fun i => (hG i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    calc
      _ = ∫⁻ x, G i x ∂(Pm 0) := (measurePreserving_eval μ i).lintegral_comp (hG i)
      _ = (Pm 0).withDensity (D i) (s i) := by rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
      _ = _ := by rw [hμ]

end ConformalCovariateShift
