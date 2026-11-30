-- Prove2me | solution 1 for SwitchingRegret.Dyadic.seq_mgf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:06:32.529794+00:00
-- url     : https://prove2.me/submissions/008b55a1-7ecc-4b38-ac6c-d8d16f2c15c9

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic.Prob

theorem Prob_seq_mgf_aux : ∀ (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : Fin N → (Fin N → ℝ) → ℝ)
    (hmeas : ∀ k, Measurable (X k))
    (hadapt : ∀ k (ω ω' : Fin N → ℝ), (∀ m, m ≤ k → ω m = ω' m) → X k ω = X k ω')
    (hstep : ∀ k (ω : Fin N → ℝ),
      ∫⁻ x, ENNReal.ofReal (Real.exp (X k (Function.update ω k x))) ∂ν ≤ 1),
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, X k ω)) ∂(Measure.pi fun _ : Fin N => ν) ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro ν _ X _ _ _
    simp
  | succ N ih =>
    intro ν _ X hmeas hadapt hstep
    -- Y k ω' := X (castSucc k) (snoc ω' 0)
    set Y : Fin N → (Fin N → ℝ) → ℝ := fun k ω' => X k.castSucc (Fin.snoc ω' 0) with hY
    have hsnoc : ∀ (x : ℝ), Measurable (fun ω' : Fin N → ℝ => (Fin.snoc ω' x : Fin (N+1) → ℝ)) := by
      intro x
      apply measurable_pi_lambda
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; exact measurable_const
      · simp only [Fin.snoc_castSucc]; exact measurable_pi_apply i
    have hYm : ∀ k, Measurable (Y k) := fun k => (hmeas _).comp (hsnoc 0)
    have hYadapt : ∀ k (ω ω' : Fin N → ℝ), (∀ m, m ≤ k → ω m = ω' m) → Y k ω = Y k ω' := by
      intro k ω ω' h
      apply hadapt
      intro m hm
      cases m using Fin.lastCases with
      | last => exact absurd hm (by simp [Fin.le_iff_val_le_val])
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact h i (Fin.castSucc_le_castSucc_iff.mp hm)
    have hYstep : ∀ k (ω : Fin N → ℝ),
        ∫⁻ x, ENNReal.ofReal (Real.exp (Y k (Function.update ω k x))) ∂ν ≤ 1 := by
      intro k ω
      have := hstep k.castSucc (Fin.snoc ω 0)
      simpa [hY, Fin.snoc_update] using this
    have IH := ih ν Y hYm hYadapt hYstep
    -- key identity for the sum
    have hsum : ∀ (ω' : Fin N → ℝ) (x : ℝ), (∑ k, X k (Fin.snoc ω' x)) =
        (∑ k, Y k ω') + X (Fin.last N) (Fin.snoc ω' x) := by
      intro ω' x
      rw [Fin.sum_univ_castSucc]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [hY]
      apply hadapt
      intro m hm
      cases m using Fin.lastCases with
      | last => exact absurd hm (by simp [Fin.le_iff_val_le_val])
      | cast i => simp only [Fin.snoc_castSucc]
    -- transport the integral
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => ν) (Fin.last N)).symm
    set F : (Fin (N+1) → ℝ) → ENNReal := fun ω => ENNReal.ofReal (Real.exp (∑ k, X k ω)) with hF
    have hFm : Measurable F := by
      apply ENNReal.measurable_ofReal.comp
      apply Real.measurable_exp.comp
      exact Finset.measurable_sum _ (fun k _ => hmeas k)
    rw [← hmp.lintegral_comp hFm]
    have hcomp : ∀ p : ℝ × (Fin N → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => ℝ) (Fin.last N)).symm p =
          Fin.snoc p.2 p.1 := by
      intro p
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
    simp_rw [hcomp]
    rw [lintegral_prod_symm]
    · calc ∫⁻ ω', ∫⁻ x, F (Fin.snoc ω' x) ∂ν ∂(Measure.pi fun _ : Fin N => ν)
          ≤ ∫⁻ ω', ENNReal.ofReal (Real.exp (∑ k, Y k ω')) ∂(Measure.pi fun _ : Fin N => ν) := by
            apply lintegral_mono
            intro ω'
            simp only [hF, hsum, Real.exp_add]
            simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            calc ENNReal.ofReal (Real.exp (∑ k, Y k ω')) *
                  ∫⁻ x, ENNReal.ofReal (Real.exp (X (Fin.last N) (Fin.snoc ω' x))) ∂ν
                ≤ ENNReal.ofReal (Real.exp (∑ k, Y k ω')) * 1 := by
                  gcongr
                  have := hstep (Fin.last N) (Fin.snoc ω' 0)
                  simpa [Fin.update_snoc_last] using this
              _ = _ := mul_one _
        _ ≤ 1 := IH
    · apply Measurable.aemeasurable
      apply hFm.comp
      apply measurable_pi_lambda
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; exact measurable_fst
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_snd

end SwitchingRegret.Dyadic.Prob

open SwitchingRegret.Dyadic.Prob

theorem solution {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : Fin N → (Fin N → ℝ) → ℝ)
    (hmeas : ∀ k, Measurable (X k))
    (hadapt : ∀ k (ω ω' : Fin N → ℝ), (∀ m, m ≤ k → ω m = ω' m) → X k ω = X k ω')
    (hstep : ∀ k (ω : Fin N → ℝ),
      ∫⁻ x, ENNReal.ofReal (Real.exp (X k (Function.update ω k x))) ∂ν ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, X k ω)) ∂(Measure.pi fun _ : Fin N => ν) ≤ 1 :=
  Prob_seq_mgf_aux N ν X hmeas hadapt hstep
