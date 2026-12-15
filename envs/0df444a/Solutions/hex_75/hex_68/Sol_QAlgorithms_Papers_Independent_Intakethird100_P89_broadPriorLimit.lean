-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P89.broadPriorLimit
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:54:04.582974+00:00
-- url     : https://prove2.me/submissions/a293b94a-535f-4257-8fe8-2fb3c24c05d1

import Definitions.hex_6a.hex_81.Def_QAlgorithms_Papers_Independent_Intakethird100_P89

noncomputable section

open MeasureTheory Filter

open scoped BigOperators ENNReal Topology ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq


open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClassChannel tensorApply traceSize)

open QAlgorithms.Papers.Independent.Dependency50.P39
  (coherentKet coherentCoefficient operatorOfMatrix husimiQ HasFockMatrix CoherentRealized)

open QAlgorithms.Papers.Independent.Frontier30.P14 (weylCharacteristic)

open QAlgorithms.Papers.Independent.Claimed50.P19
  (Cov FockIndex DensityKernel PhysicalCovariance CharacteristicSummable
   multimodeWeylTrace covarianceCharacteristicValue standardFormCovariance)

open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

open QAlgorithms.Papers.Independent.Gap48.P26 (PhaseInsensitive coherentKernel)

open QAlgorithms.Entanglement (partialTransposeFirst)


open QAlgorithms.Papers.Independent.Intakethird100.P89

lemma bpl_ub (lambda r : ℝ) (hl : 0 < lambda) (p : ℝ × ℝ)
    (hp : p ∈ entanglementAccessibleRegion r) :
    phaseInsensitiveFidelityFormula lambda p.1 p.2 ≤
      2 * (2 + lambda * (1 + Real.exp (-2 * r))) /
        ((1 + Real.exp (-2 * r)) * (4 + lambda * (1 + Real.exp (-2 * r)))) := by
  obtain ⟨t, y⟩ := p
  obtain ⟨h0, h1, h2⟩ := hp
  simp only at h0 h1 h2
  unfold phaseInsensitiveFidelityFormula
  simp only
  have he : 0 < Real.exp (-2 * r) := Real.exp_pos _
  generalize hk : 1 + Real.exp (-2 * r) = k at *
  have hk1 : 1 < k := by linarith
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt h0
  generalize Real.sqrt t = s at *
  have hy : (k - 1) * (1 + t) ≤ y := by rw [← hk]; simpa using h2
  have hD : 0 < 2 * (1 - s) ^ 2 + lambda * (1 + y + t) := by
    have : 0 ≤ y := le_trans (abs_nonneg _) h1
    nlinarith [sq_nonneg (1 - s)]
  rw [div_le_div_iff₀ hD (by positivity)]
  have hD0 : 2 * (1 - s) ^ 2 + lambda * (k * (1 + s ^ 2)) ≤ 2 * (1 - s) ^ 2 + lambda * (1 + y + t) := by
    have : k * (1 + t) ≤ 1 + y + t := by nlinarith
    rw [hst]
    nlinarith
  have hc : 0 < 2 + lambda * k := by positivity
  have key : lambda * k * (4 + lambda * k) ≤ (2 + lambda * k) * (2 * (1 - s) ^ 2 + lambda * (k * (1 + s ^ 2))) := by
    nlinarith [sq_nonneg ((2 + lambda * k) * s - 2)]
  nlinarith [mul_le_mul_of_nonneg_left hD0 hc.le]

lemma bpl_tau (r : ℝ) :
    Tendsto (fun lambda => optimalTau lambda r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hc : ContinuousAt (fun lambda : ℝ => stationaryTau lambda r) 0 := by
    unfold stationaryTau
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have := Real.exp_pos r
    simp
  have h0 : stationaryTau 0 r = 1 := by
    unfold stationaryTau
    have := Real.exp_pos r
    simp only [zero_mul, add_zero]
    rw [pow_two, ← Real.exp_add, ← two_mul]
    exact div_self (Real.exp_pos _).ne'
  have h1 : Tendsto (fun lambda => max (Real.tanh r) (stationaryTau lambda r)) (nhds 0)
      (nhds (max (Real.tanh r) 1)) := by
    have := hc.tendsto
    rw [h0] at this
    exact tendsto_const_nhds.max this
  have h2 : max (Real.tanh r) 1 = 1 := max_eq_right (Real.tanh_lt_one r).le
  rw [h2] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem solution (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun lambda => optimalTau lambda r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
    Tendsto (fun lambda => optimalNoise lambda r) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (2 * Real.exp (-2 * r))) ∧
    Tendsto (fun lambda => scalarOptimum lambda r) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (1 / (1 + Real.exp (-2 * r)))) ∧
    Tendsto (fun lambda => familyMinA r (optimalTau lambda r)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Real.cosh (2 * r))) ∧
    Tendsto (fun lambda => familyMinB r (optimalTau lambda r)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Real.cosh (2 * r))) ∧
    Tendsto (fun lambda => familyMinC r (optimalTau lambda r)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Real.sinh (2 * r))) ∧
    Tendsto (fun lambda => Real.sqrt (optimalTau lambda r)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have ht := bpl_tau r
  have hB : ContinuousAt (familyMinB r) 1 := by
    unfold familyMinB familyDenominator
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have hB1 : familyMinB r 1 = Real.cosh (2 * r) := by
    unfold familyMinB familyDenominator
    simp [Real.cosh_eq]
    rw [show -(2 * r) = -2 * r by ring]
    ring
  have hA : ContinuousAt (familyMinA r) 1 := by
    unfold familyMinA familyA
    apply ContinuousAt.div (by exact (hB.add (by fun_prop))) (by fun_prop)
    simp
  have hA1 : familyMinA r 1 = Real.cosh (2 * r) := by
    unfold familyMinA familyA
    simp [hB1]
  have hC : ContinuousAt (familyMinC r) 1 := by
    unfold familyMinC familyC
    apply ContinuousAt.div (by exact (hB.sub (by fun_prop))) (by fun_prop)
    simp
  have hC1 : familyMinC r 1 = Real.sinh (2 * r) := by
    unfold familyMinC familyC
    simp [hB1, Real.cosh_eq, Real.sinh_eq]
    rw [show -(2 * r) = -2 * r by ring]
    ring
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : Tendsto (fun lambda => Real.exp (-2 * r) * (1 + optimalTau lambda r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-2 * r) * (1 + 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add ht)
    have e : Real.exp (-2 * r) * (1 + 1) = 2 * Real.exp (-2 * r) := by ring
    rw [e] at this
    exact this.congr (fun l => by simp [optimalNoise])
  · set k := 1 + Real.exp (-2 * r) with hk
    have he : 0 < Real.exp (-2 * r) := Real.exp_pos _
    have hk0 : 0 < k := by positivity
    have hub : ∀ lambda : ℝ, 0 < lambda → scalarOptimum lambda r ≤
        2 * (2 + lambda * k) / (k * (4 + lambda * k)) := by
      intro lambda hl
      apply csSup_le
      · exact ⟨_, (1, 2 * Real.exp (-2 * r)), ⟨by norm_num, by norm_num; positivity, by norm_num; nlinarith⟩, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact bpl_ub lambda r hl p hp
    have hlb : ∀ lambda : ℝ, 0 < lambda → 1 / k ≤ scalarOptimum lambda r := by
      intro lambda hl
      have hmem : (1, 2 * Real.exp (-2 * r)) ∈ entanglementAccessibleRegion r :=
        ⟨by norm_num, by norm_num; positivity, by norm_num; nlinarith⟩
      have hval : phaseInsensitiveFidelityFormula lambda 1 (2 * Real.exp (-2 * r)) = 1 / k := by
        unfold phaseInsensitiveFidelityFormula
        simp only [Real.sqrt_one]
        rw [hk]
        field_simp
        ring
      rw [← hval]
      apply le_csSup
      · refine ⟨2 * (2 + lambda * k) / (k * (4 + lambda * k)), ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        exact bpl_ub lambda r hl p hp
      · exact ⟨_, hmem, rfl⟩
    have hlim : Tendsto (fun lambda : ℝ => 2 * (2 + lambda * k) / (k * (4 + lambda * k)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / k)) := by
      have hc : ContinuousAt (fun lambda : ℝ => 2 * (2 + lambda * k) / (k * (4 + lambda * k))) 0 := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        simp; positivity
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      convert this using 2
      simp
      field_simp
      norm_num
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [self_mem_nhdsWithin] with l hl using hlb l hl
    · filter_upwards [self_mem_nhdsWithin] with l hl using hub l hl
  · have := (hA.tendsto.comp ht)
    rw [hA1] at this
    exact this
  · have := (hB.tendsto.comp ht)
    rw [hB1] at this
    exact this
  · have := (hC.tendsto.comp ht)
    rw [hC1] at this
    exact this
  · have := (Real.continuous_sqrt.tendsto 1).comp ht
    simpa [Function.comp_def] using this

end
