-- Prove2me | solution 1 for rogozinActualStableHeightPowerFromExpClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:21:20.834608+00:00
-- url     : https://prove2.me/submissions/13701e96-5878-44a3-8ce2-484130838b51

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Theorems.hex_09.hex_ca.Thm_Kyprianou_Ch06_expClockSupremumActualLadderRatio
import Mathlib
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- A stable exponential-supremum scaling identity and time-only power law
force the ascending ladder height's pure power at zero time discount. -/
private lemma rbHeightScalingLimit (κ : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (alpha rho c : ℝ)
    (ha : 0 < alpha) (hc : 0 < c)
    (hL : ∀ s : ℝ, 0 < s → 0 < L s)
    (hRatio : ∀ q l : ℝ, 0 < q → 0 < l →
      κ q l * L (l * q ^ (-(1/alpha))) = c * q ^ rho)
    (hBoundary : ∀ l : ℝ, 0 < l →
      Tendsto (fun q => κ q l) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (κ 0 l))) :
    ∀ l : ℝ, 0 < l → κ 0 l = l ^ (alpha*rho) * κ 0 1 := by
  intro l hl
  let r := l ^ alpha
  have hr : 0 < r := Real.rpow_pos_of_pos hl _
  let m := l ^ (alpha*rho)
  have hm : 0 < m := Real.rpow_pos_of_pos hl _
  have hHom (q : ℝ) (hq : 0 < q) : κ q l = m * κ (q/r) 1 := by
    have hqr : 0 < q/r := div_pos hq hr
    have hrp : r ^ (-(1/alpha)) = l⁻¹ := by
      unfold r
      rw [← Real.rpow_mul hl.le, show alpha * (-(1/alpha)) = -(1:ℝ) by
        field_simp [ha.ne'], Real.rpow_neg_one]
    have hArg : (q/r) ^ (-(1/alpha)) = l * q ^ (-(1/alpha)) := by
      rw [Real.div_rpow hq.le hr.le,hrp]
      field_simp [hl.ne']
      <;> ring
    have hrm : r ^ rho = m := by
      unfold r m
      rw [Real.rpow_mul hl.le]
    have he1 := hRatio q l hq hl
    have he2 := hRatio (q/r) 1 hqr (by norm_num)
    rw [one_mul,hArg,Real.div_rpow hq.le hr.le,hrm] at he2
    have mulH : 0 < L (l * q ^ (-(1 / alpha))) :=
      hL _ (mul_pos hl (Real.rpow_pos_of_pos hq _))
    apply mul_right_cancel₀ mulH.ne'
    calc
      κ q l * L (l * q ^ (-(1 / alpha))) = c * q ^ rho := he1
      _ = m * (c * (q ^ rho / m)) := by field_simp [hm.ne']
      _ = (m * κ (q/r) 1) * L (l * q ^ (-(1 / alpha))) := by rw [← he2]; ring
  have hMap : Tendsto (fun q : ℝ => q/r) (𝓝[Ioi (0:ℝ)] 0) (𝓝[Ioi (0:ℝ)] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have ht : ContinuousAt (fun q : ℝ => q/r) (0:ℝ) := continuousAt_id.div_const r
      have he := ht.tendsto.mono_left (show 𝓝[Ioi (0:ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa only [zero_div] using he
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact div_pos hq hr
  have hR : Tendsto (fun q => m * κ (q/r) 1) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (m * κ 0 1)) := tendsto_const_nhds.mul ((hBoundary 1 (by norm_num)).comp hMap)
  have hF : (fun q => κ q l) =ᶠ[𝓝[Ioi (0:ℝ)] 0] (fun q => m * κ (q/r) 1) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hHom q hq
  have hNe : (𝓝[Ioi (0:ℝ)] 0).NeBot := by
    first | infer_instance | exact nhdsGT_neBot _
  exact tendsto_nhds_unique (hBoundary l hl) (hR.congr' hF.symm)

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (expTime : Real → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hExpTimeMeas : ∀ alpha : Real, 0 < alpha → Measurable (expTime alpha))
    (hExpTime : ∀ (alpha : Real), 0 < alpha →
      ∀ t : NNReal,
        P {omega | t < expTime alpha omega} =
          ENNReal.ofReal (Real.exp (-alpha * (t : Real))))
    (hExpIndependent : ∀ alpha : Real, 0 < alpha →
      ∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | expTime alpha omega ∈ B ∧
          (∀ i : Fin m, X (times i) omega ∈ A i)} =
            P {omega | expTime alpha omega ∈ B} *
            P {omega |
              ∀ i : Fin m, X (times i) omega ∈ A i})
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (kappa : ℝ → ℝ → ℝ)
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hK : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℝ)
        else Real.exp (-a * ((tau.untopD 0 : NNReal):ℝ) -
          b * runningMaximum X (tau.untopD 0) w) ∂P) =
      Real.exp (-(t:ℝ) * kappa a b))
    (alpha rho c : ℝ) (ha : 0 < alpha) (hc : 0 < c)
    (hTimePower : ∀ q : ℝ, 0 < q → kappa q 0 = c*q^rho)
    (hBoundary : ∀ l : ℝ, 0 < l →
      Tendsto (fun q => kappa q l) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (kappa 0 l)))
    (hPositive : ∀ l : ℝ, 0 < l →
      0 < ∫ w, Real.exp (-l * runningMaximum X (expTime 1 w) w) ∂P)
    (hScale : ∀ q l : ℝ, 0 < q → 0 < l →
      (∫ w, Real.exp (-l * runningMaximum X (expTime q w) w) ∂P) =
      ∫ w, Real.exp (-(l*q^(-(1/alpha))) * runningMaximum X (expTime 1 w) w) ∂P) :
    ∀ l : ℝ, 0 < l → kappa 0 l = l^(alpha*rho)*kappa 0 1 := by
  apply rbHeightScalingLimit kappa (fun l => ∫ w, Real.exp
    (-l * runningMaximum X (expTime 1 w) w) ∂P) alpha rho c ha hc hPositive ?_ hBoundary
  intro q l hq hl
  have h := expClockSupremumActualLadderRatio P X expTime hX hExpTimeMeas
    hExpTime hExpIndependent hNonSub L F kappa hL hK q hq
  have e := h.2 l hl.le
  rw [hScale q l hq hl, hTimePower q hq] at e
  exact e
