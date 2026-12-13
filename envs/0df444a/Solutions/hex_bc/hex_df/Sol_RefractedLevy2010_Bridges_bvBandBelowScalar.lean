-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandBelowScalar
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:19:40.925969+00:00
-- url     : https://prove2.me/submissions/6ac6872e-35e7-48b4-a9ed-9d7f885bfcc2

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_72.hex_d1.Thm_RefractedLevy2010_Bridges_bvRefractionExistence
import Theorems.hex_b9.hex_8a.Thm_RefractedLevy2010_Bridges_classicalBandRealMass
import Theorems.hex_6c.hex_d9.Thm_RefractedLevy2010_Bridges_bvBandOccupationBelow
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_d4.hex_a7.Thm_RefractedLevy2010_Bridges_inclusiveEntranceClock
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 550000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (hb : 0 < b) (hba : b < a) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (B : Set ℝ) (hB : MeasurableSet B) (p : ℝ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp : ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      occupation P U q (fun ω => min (lower U 0 ω) (upper U a ω)) B = ENNReal.ofReal (p x))
    (hRestart : ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A →
        (∀ ω, T ω < min (lower U 0 ω) (upper U a ω) → ω ∈ A) →
        (∀ ω ∈ A, T ω ≤ min (lower U 0 ω) (upper U a ω) ∧ T ω < ⊤) →
        let K := fun ω => min (lower U 0 ω) (upper U a ω)
        occupation P U q K B = occupation P U q (fun ω => min (T ω) (K ω)) B +
          ENNReal.ofReal (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P)) :
    let D := B ∩ Icc 0 b
    let R := ((∫ y in D,W (b-y))+p b)/W b
    ∀ x ≤ b, p x = W x*R-∫ y in D,W (x-y) := by
  intro D R x hxb
  obtain ⟨U,hU,_⟩ := Bridges.bvRefractionExistence X hcomplete δ b x hδ hBV
  by_cases hx : 0 ≤ x
  · have hno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => (hδ.1.trans (hδ.2 hBV)).not_ge h.2
    have hWb := Bridges.scalePositiveOnInterior X hno q hq.le W hW b hb
    have hPart := Bridges.bvBandOccupationBelow X δ b q a x hδ hBV hq hb hba hx hxb W hW B hB U hU p
      (hp x U hU) (fun T hT => ?_)
    rotate_left
    · let K := fun ω => min (lower U 0 ω) (upper U a ω)
      let A := {ω | T ω < K ω}
      have hKs : IsStoppingTime 𝓕 K :=
        ((Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2).min
          ((Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1)
      have hA : MeasurableSet[hT.measurableSpace] A := by
        have he : A = ({ω | T ω ≤ K ω} : Set Ω) \ {ω | T ω = K ω} := by
          ext ω; change T ω < K ω ↔ T ω ≤ K ω ∧ T ω ≠ K ω; exact lt_iff_le_and_ne
        rw [he]
        exact (hT.measurableSet_le_stopping_time hKs).diff (hT.measurableSet_eq_stopping_time hKs)
      exact hRestart x U hU T hT A hA (fun _ H => H)
        (fun ω H => ⟨(show T ω < K ω from H).le,(show T ω < K ω from H).trans_le le_top⟩)
    obtain ⟨hB',hB0⟩ := Bridges.classicalBandRealMass X hno q hq.le W hW b x hb ⟨hx,hxb⟩ B hB
    have hP₀ := mul_nonneg (div_nonneg (hW.2.1 x hx) hWb.le) (hp0 b)
    rw [hB',← ENNReal.ofReal_add hB0 hP₀] at hPart
    have hEq := (ENNReal.ofReal_eq_ofReal_iff (hp0 x) (add_nonneg hB0 hP₀)).mp hPart
    rw [hEq]
    dsimp [R,D]
    ring
  · have hl : ∀ᵐ ω ∂P, lower U 0 ω = 0 := by
      filter_upwards [hU.2.2] with ω h
      have h0 : U 0 ω = x := by simpa [X.X_zero] using h 0
      have hh : U 0 ω ∈ Iio (0 : ℝ) := h0 ▸ lt_of_not_ge hx
      unfold lower
      rw [show (⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ U t ω < 0), (t : ℝ≥0∞)) =
          (⨅ t : ℝ≥0, ⨅ (_ : U t ω ∈ Iio (0 : ℝ)), (t : ℝ≥0∞)) from
        Bridges.inclusiveEntranceClock (fun t => U t ω) (Iio 0) isOpen_Iio (hU.2.1.2.1 ω 0)]
      exact le_antisymm ((iInf_le _ (0 : ℝ≥0)).trans (iInf_le _ hh)) bot_le
    have hZ : ENNReal.ofReal (p x) = 0 := by
      rw [← hp x U hU,occupation]
      calc
        _ = ∫⁻ _ω : Ω, (0 : ℝ≥0∞) ∂P := lintegral_congr_ae (hl.mono fun ω h => by simp [h])
        _ = 0 := lintegral_zero
    have hpz : p x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hZ) (hp0 x)
    rw [hpz,hW.1 x (lt_of_not_ge hx),zero_mul]
    have hZ' : (∫ y in D,W (x-y)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (hB.inter measurableSet_Icc) (μ := volume)] with y hy
      exact hW.1 _ ((sub_le_self _ hy.2.1).trans_lt (lt_of_not_ge hx))
    rw [hZ',sub_zero]
