-- Prove2me | solution 1 for actualAscendingTimeTiltFiniteFromUnitTimeClockNormalizationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:19:14.163623+00:00
-- url     : https://prove2.me/submissions/4942ea5c-b579-4e20-b264-a138dada1bae

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- The actual unit-time Wiener–Hopf normalization forces both time
Laplace rates to be positive, hence the original ascending renewal
potential is finite in every bounded chronological time band. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L K : NNReal → Ω → NNReal)
    (U V : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hY : IsRealLevyProcess P (fun t w => -X t w))
    (hLm : ∀ t, Measurable (L t)) (hKm : ∀ t, Measurable (K t))
    (hLmono : ∀ᵐ w ∂P, Monotone (fun r => L r w))
    (hKmono : ∀ᵐ w ∂P, Monotone (fun r => K r w))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (hV : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      V B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime K s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum (fun t w => -X t w) (t.untopD 0) w) ∈ B} ∂volume)
    (κ kHat : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp
          (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ a b))
    (hkHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime K r w
        if t = ⊤ then 0 else Complex.exp
          (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum (fun t w => -X t w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kHat a b))
    (hNorm : Real.log (∫ w, let t := inverseLocalTime L 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime K 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) = 1) :
    (∫⁻ z : NNReal × ℝ, ENNReal.ofReal (Real.exp (-(z.1:ℝ))) ∂U) < ⊤ := by
  have hu := actualLadderPotentialRealLaplaceOnAnySpaceV1 P X L U hX hLm hLmono hU κ hκ
    1 0 zero_le_one le_rfl
  have hv := actualLadderPotentialRealLaplaceOnAnySpaceV1 P (fun t w => -X t w)
    K V hY hKm hKmono hV kHat hkHat 1 0 zero_le_one le_rfl
  have hExp (C : NNReal → Ω → NNReal) (u : ℂ) (hu : u = (u.re:ℂ))
      (h : (∫ w, let t := inverseLocalTime C 1 w
          if t = ⊤ then (0:ℂ) else Complex.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) =
        Complex.exp (-u)) :
      (∫ w, let t := inverseLocalTime C 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) =
        Real.exp (-u.re) := by
    let f (w : Ω) : ℝ := let t := inverseLocalTime C 1 w
      if t = ⊤ then 0 else Real.exp (-((t.untopD 0 : NNReal):ℝ))
    have hF : (∫ w, (f w : ℂ) ∂P) = Complex.exp (-u) := by
      convert h using 1
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp only [f]
      split_ifs <;> simp [Complex.ofReal_exp]
    have hi : (∫ w, (f w : ℂ) ∂P) = (((∫ w, f w ∂P) : ℝ) : ℂ) := by apply integral_ofReal
    rw [hi,hu,← Complex.ofReal_neg,← Complex.ofReal_exp] at hF
    exact_mod_cast hF
  have hun := hκ (1:ℂ) 0 (by simp) (by simp) 1
  have hvn := hkHat (1:ℂ) 0 (by simp) (by simp) 1
  have heu := hExp L (κ 1 0) (by simpa using hu.1) (by simpa using hun)
  have hev := hExp K (kHat 1 0) (by simpa using hv.1) (by simpa using hvn)
  rw [heu,hev,Real.log_exp,Real.log_exp,neg_mul_neg] at hNorm
  have hpos : 0 < (κ 1 0).re := by
    apply lt_of_le_of_ne (by simpa using hu.2.1)
    intro h
    rw [← h,zero_mul] at hNorm
    exact zero_ne_one hNorm
  let c (z : NNReal × ℝ) : ℝ × ℝ := ((z.1:ℝ),z.2)
  let f (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-z.1))
  have hc : Measurable c :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp measurable_fst.neg)
  have hTilt : (∫⁻ z, f z ∂(U.map c)) = (ENNReal.ofReal (κ 1 0).re)⁻¹ := by
    simpa [f,c] using hu.2.2
  rw [lintegral_map hf hc] at hTilt
  change (∫⁻ z, f (c z) ∂U) < ⊤
  rw [hTilt]
  exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hpos)
