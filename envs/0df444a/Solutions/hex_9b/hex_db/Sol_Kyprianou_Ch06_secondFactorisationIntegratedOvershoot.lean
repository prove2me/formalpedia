-- Prove2me | solution 1 for Kyprianou.Ch06.secondFactorisationIntegratedOvershoot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:50:20.132031+00:00
-- url     : https://prove2.me/submissions/a6d27122-aa09-4b81-83fb-0653e6f9eb1c

import Theorems.hex_09.hex_ca.Thm_Kyprianou_Ch06_expClockSupremumActualLadderRatio
import Theorems.hex_d2.hex_9f.Thm_Kyprianou_Ch06_weightedSupremumTailKernel
import Theorems.hex_1f.hex_70.Thm_Kyprianou_Ch06_nonnegativeLaplaceDerivative
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology
open Kyprianou.Ch06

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
    (hStrictPassage : (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      AEMeasurable (fun omega => runningMaximum X (expTime alpha omega) omega) P ∧
      AEMeasurable (firstEntranceTime X 0 (Set.Ioi x)) P ∧
      0 < (∫ omega, Real.exp (-beta *
        runningMaximum X (expTime alpha omega) omega) ∂P)) ∧
    (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      (∫ omega,
        let tau := firstEntranceTime X 0 (Set.Ioi x) omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
          beta * X (tau.untopD 0) omega) ∂P) =
      (∫ omega,
        if x < runningMaximum X (expTime alpha omega) omega
        then Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega)
        else (0 : Real) ∂P) /
      (∫ omega,
        Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega) ∂P))) :
    (¬ IsSubordinatorProcess P X →
      ∀ (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
        (kappa : Real → Real → Real),
        IsAdmissibleLocalTimeAtMaximum P F X L →
        (∀ (alpha beta : Real), 0 ≤ alpha → 0 ≤ beta →
      ∀ t : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L t omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
            beta * runningMaximum X (tau.untopD 0) omega) ∂P) =
        Real.exp (-(t : Real) * kappa alpha beta)) →
      (∀ (alpha beta q : Real),
      0 < alpha → 0 ≤ beta → 0 < q →
      kappa alpha q ≠ 0 ∧
      (q = beta →
        DifferentiableAt Real (fun u => kappa alpha u) beta) ∧
      (∫ x in Set.Ioi (0 : Real),
        Real.exp (-q * x) *
          (∫ omega,
            let tau := firstEntranceTime X 0 (Set.Ioi x) omega
            if tau = ⊤ then (0 : Real)
            else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
              beta * (X (tau.untopD 0) omega - x)) ∂P) ∂volume) =
      (if q = beta then
        deriv (fun u => kappa alpha u) beta /
          kappa alpha beta
      else
        (kappa alpha q - kappa alpha beta) /
          ((q - beta) * kappa alpha q)))) := by
  intro hNot L F kappa hL hKappa alpha beta q ha hb hq
  let M : Omega → ℝ := fun w => runningMaximum X (expTime alpha w) w
  have hm : AEMeasurable M P := (hStrictPassage.1 alpha beta 0 ha hb).1
  have hCad := Kyprianou.Ch06.Bridges.genericCadlag P X hX.2.2.2.2
  have hn : ∀ᵐ w ∂P, 0 ≤ M w := by
    filter_upwards [hCad,hX.2.1] with w hcad hzero
    have hbd := Kyprianou.Ch03.reflectionSignedCompactBoundV1
      (fun t => X t w) hcad 1 (expTime alpha w)
    have hb' : BddAbove ((fun t => X t w) '' Icc 0 (expTime alpha w)) := by
      simpa using hbd
    change 0 ≤ runningMaximum X (expTime alpha w) w
    rw [runningMaximum, ← hzero]
    exact le_csSup hb' ⟨0, ⟨le_rfl,zero_le⟩,rfl⟩
  let Q : Measure ℝ := P.map M
  let _ : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hm
  have hs : Q (Iio 0) = 0 := by
    dsimp [Q]
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iio]
    have h := ae_iff.mp hn
    have he : M ⁻¹' Iio 0 = {w | ¬ 0 ≤ M w} := by ext w; simp [not_le]
    rw [he]
    exact h
  let A : ℝ → ℝ := fun a => ∫ z, Real.exp (-a*z) ∂Q
  let C : ℝ := kappa alpha 0
  have hmap (a : ℝ) : A a = ∫ w, Real.exp (-a * M w) ∂P := by
    exact integral_map hm (by fun_prop)
  have hpos (a : ℝ) (h : 0 ≤ a) : 0 < A a := by
    rw [hmap]
    exact (hStrictPassage.1 alpha a 0 ha h).2.2
  obtain ⟨hC,hEq⟩ := expClockSupremumActualLadderRatio P X expTime hX
    hExpTimeMeas hExpTime hExpIndependent hNot L F kappa hL hKappa alpha ha
  have hk (a : ℝ) (h : 0 ≤ a) : kappa alpha a = C / A a := by
    apply (eq_div_iff (hpos a h).ne').mpr
    rw [hmap]
    exact hEq a h
  have hkn (a : ℝ) (h : 0 ≤ a) : kappa alpha a ≠ 0 := by
    rw [hk a h]
    exact div_ne_zero hC.ne' (hpos a h).ne'
  let B : ℝ := ∫ z, z * Real.exp (-beta*z) ∂Q
  have hd (h : q = beta) :
      HasDerivAt (fun u => kappa alpha u) (C * B / A beta ^ 2) beta := by
    have hD := nonnegativeLaplaceDerivative Q hs beta (h ▸ hq)
    have hc : HasDerivAt (fun _ : ℝ => C) 0 beta := hasDerivAt_const _ _
    have hh := hc.div hD (hpos beta hb).ne'
    have he : (fun u : ℝ => kappa alpha u) =ᶠ[𝓝 beta] (fun u => C / A u) := by
      filter_upwards [Ioi_mem_nhds (h ▸ hq)] with u hu
      exact hk u (le_of_lt hu)
    change HasDerivAt (fun u => C / A u)
      ((0 * A beta - C * (-B)) / A beta ^ 2) beta at hh
    rw [show (0 * A beta - C * (-B)) / A beta ^ 2 = C * B / A beta ^ 2 by ring] at hh
    exact hh.congr_of_eventuallyEq he
  have htail (x : ℝ) :
      (∫ w, if x < M w then Real.exp (-beta * M w) else (0 : ℝ) ∂P) =
        ∫ z in Ioi x, Real.exp (-beta*z) ∂Q := by
    rw [← integral_indicator measurableSet_Ioi,
      integral_map hm (Measurable.aestronglyMeasurable
        (Measurable.indicator (by fun_prop) measurableSet_Ioi))]
    apply integral_congr_ae
    filter_upwards [] with w
    by_cases hw : x < M w <;> simp [hw]
  have hpass (x : ℝ) :
      (∫ w,
        let tau := firstEntranceTime X 0 (Ioi x) w
        if tau = ⊤ then (0 : ℝ)
        else Real.exp (-alpha * (↑(tau.untopD 0) : ℝ) -
          beta * (X (tau.untopD 0) w - x)) ∂P) =
        Real.exp (beta*x) * ((∫ z in Ioi x, Real.exp (-beta*z) ∂Q) / A beta) := by
    have he := hStrictPassage.2 alpha beta x ha hb
    rw [← hmap beta, htail x] at he
    rw [← he, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp
    split_ifs with ht
    · simp
    · rw [← Real.exp_add]
      congr 1
      ring
  have houter :
      (∫ x in Ioi (0 : ℝ), Real.exp (-q*x) *
        (∫ w,
          let tau := firstEntranceTime X 0 (Ioi x) w
          if tau = ⊤ then (0 : ℝ)
          else Real.exp (-alpha * (↑(tau.untopD 0) : ℝ) -
            beta * (X (tau.untopD 0) w - x)) ∂P)) =
      (∫ x in Ioi (0 : ℝ), Real.exp ((beta-q)*x) *
        (∫ z in Ioi x, Real.exp (-beta*z) ∂Q)) / A beta := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [] with x
    have hexp : Real.exp (-q*x) * Real.exp (beta*x) = Real.exp ((beta-q)*x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hpass, ← hexp]
    ring
  have hC' : C ≠ 0 := hC.ne'
  refine ⟨hkn q hq.le,fun h => (hd h).differentiableAt,?_⟩
  rw [houter,weightedSupremumTailKernel Q beta q hb hq hs]
  split_ifs with h
  · rw [(hd h).deriv,hk beta hb]
    change B / A beta = (C * B / A beta ^ 2) / (C / A beta)
    field_simp [hC',(hpos beta hb).ne']
  · rw [hk q hq.le,hk beta hb]
    change ((A beta - A q) / (q-beta)) / A beta =
      (C / A q - C / A beta) / ((q-beta)*(C / A q))
    field_simp [hC',(hpos beta hb).ne',(hpos q hq.le).ne',sub_ne_zero.mpr h]
    <;> ring
