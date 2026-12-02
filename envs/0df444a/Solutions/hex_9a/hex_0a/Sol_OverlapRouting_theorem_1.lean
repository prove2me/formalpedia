-- Prove2me | solution 1 for OverlapRouting.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ywei
-- created : 2026-12-02T03:00:48.168565+00:00
-- url     : https://prove2.me/submissions/0e3d922a-e3c3-44d4-8c41-84730455eabd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_42.hex_aa.Thm_OverlapRouting_lemma_1
import Theorems.hex_84.hex_dc.Thm_OverlapRouting_lemma_2
import Theorems.hex_6f.hex_21.Thm_OverlapRouting_lemma_4
import Theorems.hex_db.hex_a9.Thm_OverlapRouting_lemma_5
import Theorems.hex_ee.hex_f9.Thm_OverlapRouting_proposition_1
import Theorems.hex_82.hex_ed.Thm_OverlapRouting_theorem_1_error_vanishes

open MeasureTheory ProbabilityTheory Filter OverlapRouting
open scoped Topology BigOperators

private theorem ae_customer_off_depot {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (x₀ : Point) (X : ℕ → Ω → Point)
    (hXmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X Pr)
    (hident : ∀ i, IdentDistrib (X i) (X 0) Pr Pr)
    (hnondeg : 0 < Pr {ω | X 0 ω ≠ x₀}) : ∀ᵐ ω ∂Pr, ∃ i, X i ω ≠ x₀ := by
  let away : Set Point := {x₀}ᶜ
  let events : ℕ → Set Ω := fun i => X i ⁻¹' away
  have hAway : MeasurableSet away := (measurableSet_singleton x₀).compl
  have hEvents (i : ℕ) : MeasurableSet (events i) := hAway.preimage (hXmeas i)
  have hIndependent : iIndepSet events Pr :=
    (iIndepSet_iff_meas_biInter hEvents).2 fun indices =>
      hindep.measure_inter_preimage_eq_mul indices (sets := fun _ => away) (fun _ _ => hAway)
  have hDiverges : (∑' i, Pr (events i)) = ⊤ := by
    rw [tsum_congr (fun i => (hident i).measure_mem_eq hAway)]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt hnondeg)
  have hOften : ∀ᵐ ω ∂Pr, ω ∈ Filter.limsup events atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hEvents)).2
      (measure_limsup_eq_one hEvents hIndependent hDiverges)
  filter_upwards [hOften] with ω hω
  exact (mem_limsup_iff_frequently_mem.mp hω).exists

private theorem mean_trips_converges (N' Q : ℕ) (hN' : 1 ≤ N') (hQ : 1 ≤ Q)
    (D : DemandLaw) : ∃ rInf : ℝ, Tendsto (fun M : ℕ => rAvg N' Q D M) atTop (𝓝 rInf) := by
  obtain ⟨rInf, C, hC⟩ := (OverlapRouting.lemma_4 N' Q hN' hQ D).2
  have hLimit : Tendsto (fun M : ℕ => C / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨rInf, tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hLimit)⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hDiff : rAvg N' Q D M - rInf =
      ((∑ k ∈ Finset.Icc 1 M, expTrips N' Q D M k) - M * rInf) / M := by
    unfold rAvg
    field_simp [hMpos.ne']
  rw [Real.dist_eq, hDiff, abs_div, abs_of_pos hMpos]
  exact div_le_div_of_nonneg_right (hC M M le_rfl) hMpos.le

theorem solution (N' Q : ℕ) (hN' : 1 ≤ N') (hQ : 1 ≤ Q) (D : DemandLaw) (hμ : 0 < D.mean)
    (x₀ : Point) (A : Set Point) (hA : IsCompact A)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : ℕ → Ω → Point) (hXmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X Pr)
    (hident : ∀ i, IdentDistrib (X i) (X 0) Pr Pr) (hsupp : ∀ i, ∀ᵐ ω ∂Pr, X i ω ∈ A)
    (hnondeg : 0 < Pr {ω | X 0 ω ≠ x₀}) :
    ∃ rInf : ℝ, Tendsto (fun M : ℕ => rAvg N' Q D M) atTop (𝓝 rInf) ∧
      ∀ᵐ ω ∂Pr, ∀ (α : ℝ) (ℓ : (M : ℕ) → Equiv.Perm (Fin (N' * M))),
        (∀ M, 1 ≤ M → IsAlphaOptimal α (fun i : Fin (N' * M) => X i ω) (ℓ M)) →
        Tendsto (fun M : ℕ => ZAO N' Q D x₀ M (fun i : Fin (N' * M) => X i ω) (ℓ M) /
            Zstar Q D x₀ (fun i : Fin (N' * M) => X i ω)) atTop
          (𝓝 ((Q : ℝ) * rInf / ((N' : ℝ) * D.mean))) := by
  obtain ⟨rInf, hAvg⟩ := mean_trips_converges N' Q hN' hQ D
  obtain ⟨upperConstant, _, hUpper⟩ := OverlapRouting.proposition_1 N' Q hN' hQ D
  obtain ⟨lowerConstant, _, hLower⟩ := OverlapRouting.lemma_5 N' Q hN' hQ D
  obtain ⟨cmax, hBall⟩ := hA.isBounded.subset_closedBall x₀
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hNpos : 0 < (N' : ℝ) := by exact_mod_cast (by omega : 0 < N')
  have hScale : 0 < 2 * D.mean / (Q : ℝ) := by positivity
  refine ⟨rInf, hAvg, ?_⟩
  have hError := OverlapRouting.theorem_1_error_vanishes N' Q hN' hQ D hμ
    x₀ A hA Pr X hXmeas hindep hident hsupp hnondeg
  filter_upwards [ae_all_iff.2 hsupp, ae_customer_off_depot Pr x₀ X hXmeas hindep hident hnondeg,
    hError] with ω hSupport hOffDepot hVanishes
  intro α ℓ hℓ
  let points (M : ℕ) : Fin (N' * M) → Point := fun i => X i ω
  let radiusSum (M : ℕ) : ℝ := ∑ i, dist x₀ (points M i)
  let radial (M : ℕ) : ℝ := (2 * D.mean / (Q : ℝ)) * radiusSum M
  let tour (M : ℕ) : ℝ := tspOpt (points M)
  let optimalCost (M : ℕ) : ℝ := Zstar Q D x₀ (points M)
  let aoCost (M : ℕ) : ℝ := ZAO N' Q D x₀ M (points M) (ℓ M)
  have hDistances (M : ℕ) (i : Fin (N' * M)) : dist x₀ (points M i) ≤ cmax := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hBall (hSupport i))
  obtain ⟨i, hi⟩ := hOffDepot
  have hRadius : ∀ᶠ M : ℕ in atTop, 0 < radiusSum M := by
    filter_upwards [eventually_ge_atTop (i + 1)] with M hM
    have hSize : M ≤ N' * M := by simpa using Nat.mul_le_mul_right M hN'
    let customer : Fin (N' * M) := ⟨i, (by omega : i < M).trans_le hSize⟩
    have hPositive : 0 < dist x₀ (points M customer) := dist_pos.mpr hi.symm
    exact hPositive.trans_le (Finset.single_le_sum (fun _ _ => dist_nonneg)
      (Finset.mem_univ customer))
  have hLarge : ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧ 0 < radiusSum M :=
    (eventually_ge_atTop 1).and hRadius
  have hRadial (M : ℕ) (hM : 0 < radiusSum M) : 0 < radial M := mul_pos hScale hM
  have hNormalizedError (a b : ℝ) :
      Tendsto (fun M : ℕ => (a + b * tour M) / radial M) atTop (𝓝 0) := hVanishes a b

  -- The same radial term normalizes both costs.
  have hOptBounds : ∀ᶠ M : ℕ in atTop,
      1 ≤ optimalCost M / radial M ∧
        optimalCost M / radial M ≤
          1 + (1 - 1 / (Q : ℝ)) * ((2 * cmax + tour M) / radial M) := by
    filter_upwards [hLarge] with M hM
    have hpos := hRadial M hM.2
    have hSize : 0 < N' * M := Nat.mul_pos (by omega) (by omega)
    constructor
    · apply (le_div_iff₀ hpos).2
      simpa only [one_mul] using OverlapRouting.lemma_1 Q hQ D x₀ (points M)
    · have h := div_le_div_of_nonneg_right
        (OverlapRouting.lemma_2 Q hQ D x₀ hSize (points M) cmax (hDistances M)) hpos.le
      change optimalCost M / radial M ≤
        (radial M + (1 - 1 / (Q : ℝ)) * (tour M + 2 * cmax)) / radial M at h
      rw [add_div, div_self hpos.ne', mul_div_assoc, add_comm (tour M)] at h
      exact h
  have hOptLimit : Tendsto (fun M => optimalCost M / radial M) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (hOptBounds.mono fun _ h => h.1) (hOptBounds.mono fun _ h => h.2)
    simpa using ((hNormalizedError (2 * cmax) 1).const_mul (1 - 1 / (Q : ℝ))).const_add 1

  let leading (M : ℕ) : ℝ :=
    2 * M * rAvg N' Q D M / ((N' * M : ℕ) : ℝ) * radiusSum M
  let factor (M : ℕ) : ℝ := (Q : ℝ) * rAvg N' Q D M / ((N' : ℝ) * D.mean)
  have hFactor : Tendsto factor atTop (𝓝 ((Q : ℝ) * rInf / ((N' : ℝ) * D.mean))) :=
    (hAvg.const_mul (Q : ℝ)).div_const _
  have hLeading (M : ℕ) (hM : 1 ≤ M) (hR : 0 < radiusSum M) :
      leading M / radial M = factor M := by
    have hMpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    simp only [leading, radial, factor, Nat.cast_mul]
    field_simp [hMpos.ne', hNpos.ne', hQpos.ne', hμ.ne', hR.ne']
  let deviation (Γ shift : ℝ) (M : ℕ) : ℝ :=
    (2 * Γ * cmax) / radial M +
      (α * (2 * rAvg N' Q D M + 2 * Γ + shift)) * (tour M / radial M)
  have hDeviation (Γ shift : ℝ) : Tendsto (deviation Γ shift) atTop (𝓝 0) := by
    have hWeight := ((((hAvg.const_mul 2).add_const (2 * Γ)).add_const shift).const_mul α)
    have hTour : Tendsto (fun M => tour M / radial M) atTop (𝓝 0) := by
      simpa using hNormalizedError 0 1
    simpa [deviation] using (hNormalizedError (2 * Γ * cmax) 0).add (hWeight.mul hTour)
  have hAOBounds : ∀ᶠ M : ℕ in atTop,
      factor M - deviation lowerConstant 2 M ≤ aoCost M / radial M ∧
        aoCost M / radial M ≤ factor M + deviation upperConstant 3 M := by
    filter_upwards [hLarge] with M hM
    have hpos := hRadial M hM.2
    have hl := div_le_div_of_nonneg_right
      (hLower lowerConstant (Or.inl rfl) x₀ M hM.1 (points M) cmax (hDistances M) α (ℓ M)
        (hℓ M hM.1)) hpos.le
    have hu := div_le_div_of_nonneg_right
      (hUpper upperConstant (Or.inl rfl) x₀ M hM.1 (points M) cmax (hDistances M) α (ℓ M)
        (hℓ M hM.1)) hpos.le
    change (leading M - 2 * lowerConstant * cmax -
      α * (2 * rAvg N' Q D M + 2 * lowerConstant + 2) * tour M) / radial M ≤
      aoCost M / radial M at hl
    change aoCost M / radial M ≤ (leading M + 2 * upperConstant * cmax +
      α * (2 * rAvg N' Q D M + 2 * upperConstant + 3) * tour M) / radial M at hu
    rw [sub_div, sub_div, hLeading M hM.1 hM.2] at hl
    rw [add_div, add_div, hLeading M hM.1 hM.2] at hu
    constructor
    · simpa only [deviation, sub_add_eq_sub_sub, mul_div_assoc] using hl
    · simpa only [deviation, add_assoc, mul_div_assoc] using hu
  have hAOLimit : Tendsto (fun M => aoCost M / radial M) atTop
      (𝓝 ((Q : ℝ) * rInf / ((N' : ℝ) * D.mean))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
      (hAOBounds.mono fun _ h => h.1) (hAOBounds.mono fun _ h => h.2)
    · simpa using hFactor.sub (hDeviation lowerConstant 2)
    · simpa using hFactor.add (hDeviation upperConstant 3)
  have hRatio := hAOLimit.div hOptLimit one_ne_zero
  have hCancel : (fun M => (aoCost M / radial M) / (optimalCost M / radial M)) =ᶠ[atTop]
      (fun M => aoCost M / optimalCost M) := by
    filter_upwards [hRadius] with M hM
    exact div_div_div_cancel_right₀ (hRadial M hM).ne' _ _
  simpa only [div_one] using hRatio.congr' hCancel
