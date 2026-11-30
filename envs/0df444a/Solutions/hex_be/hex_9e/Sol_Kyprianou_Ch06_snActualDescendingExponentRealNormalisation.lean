-- Prove2me | solution 1 for Kyprianou.Ch06.snActualDescendingExponentRealNormalisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:12:57.350925+00:00
-- url     : https://prove2.me/submissions/9fdab2c6-5a10-44ee-88f4-409cff3c3afd

import Theorems.hex_01.hex_da.Thm_Kyprianou_Ch06_snSourcePositiveMeanEventuallyPositive
import Theorems.hex_3f.hex_4a.Thm_Kyprianou_Ch06_eventualPositiveSourceFiniteDescendingClock
import Theorems.hex_8c.hex_46.Thm_Kyprianou_Ch06_finiteClockPositiveKillingExponent
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_3f.hex_36.Thm_Kyprianou_Ch06_snSourcePositiveMeanInfimumLimit
import Theorems.hex_fd.hex_4a.Thm_Kyprianou_Ch06_realMeshRewardRatioLimit
import Theorems.hex_5c.hex_8b.Thm_Kyprianou_Ch06_actualInverseClockDiscountedMeshMixedMoment
import Theorems.hex_24.hex_25.Thm_Kyprianou_Ch06_finiteClockActualInverseTerminalMeshRewardConvergence
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Reduce the descending real normalisation to the two killed mesh identities. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Ldown : NNReal → Omega → NNReal)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hatKappa : Complex → Complex)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu)
    (hDescLocal : IsAdmissibleLocalTimeAtMaximum P F
      (fun t omega => -X t omega) Ldown)
    (hDescLaw : ∀ (t : NNReal) (beta : Complex), 0 ≤ beta.re →
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (-beta *
          (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * hatKappa beta))
    (hTail : ((∫⁻ x in Set.Iio (-1 : Real),
      nu (Set.Iio x) ∂volume) < ⊤)) :
    (∃ c : Real, 0 < c ∧
      (∀ q : Real, 0 < q →
        hatKappa (↑q : Complex) = (↑(c * (mu + q * (sigma2 : Real) / 2 +
          ∫ t in Set.Ioi (0 : Real), (1 - Real.exp (-q*t)) *
            (nu (Set.Iio (-t))).toReal)) : Complex))) := by
  let Y : NNReal → Omega → ℝ := fun t w => -X t w
  let L := Ldown
  let k : ℝ → ℝ := fun q => (hatKappa (q:ℂ)).re
  have hY := Bridges.negRealLevyProcessV2 P X hX
  have hPos := snSourcePositiveMeanEventuallyPositive P X b mu sigma2 nu hX hTriplet hNoPositiveJumps hMean
  have hFinite := eventualPositiveSourceFiniteDescendingClock P X hX F L hDescLocal hPos
  have hReal := actualKilledHeightComplexLawRealRay P Y L hatKappa hDescLaw
  have hK0 (s : NNReal) : (∫ w, if inverseLocalTime L s w = ⊤ then (0:ℝ) else 1 ∂P) =
      Real.exp (-(s:ℝ)*k 0) := by
    simpa [k] using (hReal 0 le_rfl).2 s
  have hk0 := finiteClockPositiveKillingExponent P L hFinite (k 0) hK0
  refine ⟨k 0/mu,div_pos hk0 hMean.2.2,fun q hq => ?_⟩
  have hKB (s : NNReal) : (∫ w, let tau := inverseLocalTime L s w
      if tau = ⊤ then (0:ℝ) else Real.exp (-q*runningMaximum Y (tau.untopD 0) w) ∂P) =
      Real.exp (-(s:ℝ)*k q) := (hReal q hq.le).2 s
  let f0 : Omega → ℝ := fun w => if inverseLocalTime L 1 w = ⊤ then 0 else 1
  let fb : Omega → ℝ := fun w =>
    let tau := inverseLocalTime L 1 w
    if tau = ⊤ then 0 else Real.exp (-q*runningMaximum Y (tau.untopD 0) w)
  have h0 : (∫ w, f0 w ∂P) = Real.exp (-k 0) := by simpa [f0] using hK0 1
  have hB : (∫ w, fb w ∂P) = Real.exp (-k q) := by simpa [fb] using hKB 1
  have hf0 : Integrable f0 P := by
    by_contra hn
    rw [integral_undef hn] at h0
    exact (Real.exp_pos _).ne' h0.symm
  have hfb : Integrable fb P := by
    by_contra hn
    rw [integral_undef hn] at hB
    exact (Real.exp_pos _).ne' hB.symm
  have hc := Bridges.genericCadlag P Y hY.2.2.2.2
  have hle : ∀ᵐ w ∂P, fb w ≤ f0 w := by
    filter_upwards [hc,hY.2.1] with w hcad hzero
    have hn (t : NNReal) : 0 ≤ runningMaximum Y t w := by
      have hbd : BddAbove ((fun u => Y u w) '' Icc 0 t) := by
        simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun u => Y u w) hcad 1 t
      rw [runningMaximum,← hzero]
      exact le_csSup hbd ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    dsimp only [fb,f0]
    split_ifs
    · exact le_rfl
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (hn _))
  have hki := integral_mono_ae hfb hf0 hle
  rw [hB,h0,Real.exp_le_exp] at hki
  have hkB : 0 < k q := by linarith
  have hK0d (s : NNReal) : (∫ w, let tau := inverseLocalTime L s w
      if tau = ⊤ then (0:ℝ) else Real.exp (-(0:ℝ)*((tau.untopD 0:NNReal):ℝ)) ∂P) =
      Real.exp (-(s:ℝ)*k 0) := by simpa using hK0 s
  have hKBd (s : NNReal) : (∫ w, let tau := inverseLocalTime L s w
      if tau = ⊤ then (0:ℝ) else Real.exp (-(0:ℝ)*((tau.untopD 0:NNReal):ℝ) -
        q*runningMaximum Y (tau.untopD 0) w) ∂P) =
      Real.exp (-(s:ℝ)*k q) := by simpa using hKB s
  let U : ℝ → ℕ → ℝ := fun h n => ∫ w,
    let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
    if tau = ⊤ then (0:ℝ) else Real.exp (-q*runningMaximum Y (tau.untopD 0) w) ∂P
  let V : ℝ → ℕ → ℝ := fun h n => ∫ w,
    let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
    let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
    if tauNext = ⊤ then (0:ℝ) else Real.exp (-q*runningMaximum Y (tau.untopD 0) w) ∂P
  have hU (h : ℝ) (hh : 0 < h) (n : ℕ) : U h n = Real.exp (-h*k q)^n := by
    dsimp only [U]
    rw [hKB,NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ hh.le,← Real.exp_nat_mul]
    congr 1
    ring
  have hV (h : ℝ) (hh : 0 < h) (n : ℕ) : V h n = Real.exp (-h*k 0)*Real.exp (-h*k q)^n := by
    simpa [V] using actualInverseClockDiscountedMeshMixedMoment P Y hY L F hDescLocal
      0 q (k 0) (k q) le_rfl hq.le hK0d hKBd h hh n
  have hMixed (h : ℝ) (hh : 0 < h) (n : ℕ) :
      Integrable (fun w =>
        let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:ℝ) else
          Real.exp (-q*runningMaximum Y (tau.untopD 0) w)) P := by
    by_contra hn
    have hz : V h n = 0 := integral_undef hn
    rw [hV h hh n] at hz
    exact (mul_pos (Real.exp_pos _) (pow_pos (Real.exp_pos _) _)).ne' hz
  let D := mu+q*(sigma2:ℝ)/2+∫ t in Ioi (0:ℝ), (1-Real.exp (-q*t))*(nu (Iio (-t))).toReal
  have hChrono := snSourcePositiveMeanInfimumLimit P X b mu sigma2 nu hX hTriplet hNoPositiveJumps hMean q hq
  have hlim := finiteClockActualInverseTerminalMeshRewardConvergence P Y hY L F hDescLocal
    q (k 0) (k q) (mu/D) hq.le hFinite hK0 hKB hMixed hChrono
  have hRatio := realMeshRewardRatioLimit (k 0) (k q) (mu/D) hkB U V hU hV hlim
  have hD : D ≠ 0 := by
    intro h
    rw [h,div_zero,mul_zero] at hRatio
    exact hk0.ne' hRatio.symm
  have he : k q = (k 0/mu)*D := by
    field_simp [hMean.2.2.ne',hD] at hRatio ⊢
    nlinarith [hRatio]
  rw [(hReal q hq.le).1]
  exact congrArg Complex.ofReal he
