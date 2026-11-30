-- Prove2me | solution 1 for Kyprianou.Ch06.snActualDescendingExponentNormalisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:22:11.308851+00:00
-- url     : https://prove2.me/submissions/f5c54eb4-f5ab-4f01-bef5-16f231c255e6

import Theorems.hex_be.hex_9e.Thm_Kyprianou_Ch06_snActualDescendingExponentRealNormalisation
import Theorems.hex_51.hex_d8.Thm_Kyprianou_Ch06_complexExponentEqOfLaplaceRealAxis
import Theorems.hex_2b.hex_cd.Thm_Kyprianou_Ch06_integratedTailExponentAnalytic
import Theorems.hex_91.hex_10.Thm_Kyprianou_Ch06_snFiniteMeanNegativeTailKernel
import Theorems.hex_7e.hex_7b.Thm_Kyprianou_Ch06_rationalInverseStoppingTimeModification
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Reduce the complex descending-ladder normalisation to its positive real counterpart. -/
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
      (∀ theta : Real,
        hatKappa (Complex.I * (↑theta : Complex)) =
          (↑c : Complex) *
            ((↑mu : Complex) +
              Complex.I * (↑(theta * (sigma2 : Real) / 2) : Complex) +
              ∫ x in Set.Iio (0 : Real),
                (1 - Complex.exp (Complex.I *
                   (↑(theta * x) : Complex))) *
                (↑((nu (Set.Iio x)).toReal) : Complex) ∂volume)) ∧
      (∀ q : Real, 0 ≤ q →
        hatKappa (↑q : Complex) = (↑(c * (mu + q * (sigma2 : Real) / 2 +
          ∫ t in Set.Ioi (0 : Real), (1 - Real.exp (-q*t)) *
            (nu (Set.Iio (-t))).toReal)) : Complex))) := by
  classical
  obtain ⟨c,hc,hreal⟩ := snActualDescendingExponentRealNormalisation
    P X F Ldown b mu sigma2 nu hatKappa hX hTriplet hNoPositiveJumps
    hMean hDescLocal hDescLaw hTail
  let Z : NNReal → Omega → ℝ := fun t w => -X t w
  have hZ := Bridges.negRealLevyProcessV2 P X hX
  have hCad := Bridges.genericCadlag P Z hZ.2.2.2.2
  obtain ⟨_, hkernel⟩ := snFiniteMeanNegativeTailKernel P X b mu sigma2 nu
    hX hTriplet hNoPositiveJumps hMean
  have hPath := hDescLocal.2.2.2.1.mono (fun _ hw => hw.1)
  choose T hStop hT using fun s : NNReal =>
    rationalInverseStoppingTimeModification P F Ldown
      hDescLocal.1 hDescLocal.2.1 hDescLocal.2.2.1 hPath s
  have hTm (t : NNReal) : Measurable (T t) := by
    apply measurable_of_Iic
    intro r
    cases r with
    | top => simp
    | coe r => exact hDescLocal.1.2 r _ (hStop t r)
  have hun : Measurable (fun r : WithTop NNReal => r.untopD 0) := by
    have h := (WithTop.continuousOn_untopD (0:NNReal)).measurable_piecewise
      (continuous_const (y := (0:NNReal))).continuousOn
      (measurableSet_singleton (⊤:WithTop NNReal)).compl
    convert h using 1
    funext r
    by_cases hr : r = ⊤ <;> simp [Set.piecewise,hr]
  let M : NNReal → Measure Omega := fun t => P.restrict {w | T t w ≠ ⊤}
  let Y : NNReal → Omega → ℝ := fun t w => runningMaximum Z ((T t w).untopD 0) w
  have hMs (t : NNReal) : MeasurableSet {w | T t w ≠ ⊤} :=
    ((hTm t) (measurableSet_singleton ⊤)).compl
  have hM (t : NNReal) : IsFiniteMeasure (M t) := by dsimp [M]; infer_instance
  have hYm (t : NNReal) : AEMeasurable (Y t) (M t) :=
    (Bridges.randomMaximumAEMeasurableAllTimesV2 P Z hZ _
      (hun.comp (hTm t)).aemeasurable).restrict
  have hYpos (t : NNReal) : ∀ᵐ w ∂M t, 0 ≤ Y t w := by
    apply ae_mono Measure.restrict_le_self
    filter_upwards [hCad,hZ.2.1] with w hcad hzero
    have hb : BddAbove ((fun u => Z u w) '' Icc 0 ((T t w).untopD 0)) := by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1
        (fun u => Z u w) hcad 1 ((T t w).untopD 0)
    change 0 ≤ sSup ((fun u => Z u w) '' Icc 0 ((T t w).untopD 0))
    rw [← hzero]
    exact le_csSup hb ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hLaw (t : NNReal) (z : ℂ) (hz : 0 ≤ z.re) :
      (∫ w, Complex.exp (-z*(Y t w:ℂ)) ∂M t) =
        Complex.exp (-((t:ℝ):ℂ)*hatKappa z) := by
    rw [← hDescLaw t z hz]
    change (∫ w in {w | T t w ≠ ⊤}, Complex.exp (-z*(Y t w:ℂ)) ∂P) = _
    rw [← integral_indicator (hMs t)]
    apply integral_congr_ae
    filter_upwards [hT t] with w hw
    simp [Y,Z,hw,Set.indicator_apply]
  let g : ℝ → ℝ := fun t => (nu (Iio (-t))).toReal
  have hg : Measurable g :=
    ((show Antitone (fun t : ℝ => nu (Iio (-t))) from fun _ _ hab =>
      measure_mono (Iio_subset_Iio (neg_le_neg hab))).measurable).ennreal_toReal
  let G : ℂ → ℂ := fun z => (↑(c*mu):ℂ) + (↑(c*((sigma2:ℝ)/2)):ℂ)*z +
    ∫ t in Ioi (0:ℝ), (1-Complex.exp (-z*(t:ℂ)))*(↑(c*g t):ℂ)
  have hG (t : NNReal) : DiffContOnCl ℂ
      (fun z => Complex.exp (-((t:ℝ):ℂ)*G z)) {z : ℂ | 0 < z.re} :=
    integratedTailExponentAnalytic g hg (fun _ _ => ENNReal.toReal_nonneg)
      hkernel (c*mu) (c*((sigma2:ℝ)/2)) c
      (mul_nonneg hc.le (div_nonneg sigma2.coe_nonneg (by norm_num))) hc.le t
  have hGreal (q : ℝ) :
      G (q:ℂ) = (↑(c*(mu+q*(sigma2:ℝ)/2+
        ∫ t in Ioi (0:ℝ), (1-Real.exp (-q*t))*g t)):ℂ) := by
    dsimp [G]
    have he : (fun t : ℝ => (1-Complex.exp (-(q:ℂ)*(t:ℂ)))*(↑(c*g t):ℂ)) =
        (fun t : ℝ => (↑(c*((1-Real.exp (-q*t))*g t)):ℂ)) := by
      funext t
      have hE : Complex.exp (-(q:ℂ)*(t:ℂ)) = (Real.exp (-q*t):ℂ) := by
        rw [Complex.ofReal_exp]
        push_cast
        rfl
      rw [hE]
      push_cast
      ring
    rw [he]
    have hI : (∫ t in Ioi (0:ℝ), (↑(c*((1-Real.exp (-q*t))*g t)):ℂ)) =
        (↑(∫ t in Ioi (0:ℝ), c*((1-Real.exp (-q*t))*g t)):ℂ) :=
      integral_ofReal
    rw [hI,integral_const_mul]
    push_cast
    ring
  have hEq := complexExponentEqOfLaplaceRealAxis M Y hM hYm hYpos
    hatKappa G hLaw hG (fun q hq => (hreal q hq).trans (hGreal q).symm)
  refine ⟨c,hc,?_,fun q hq => (hEq (q:ℂ) (by simpa using hq)).trans (hGreal q)⟩
  intro theta
  rw [hEq _ (by simp)]
  dsimp only [G]
  have he : (∫ t in Ioi (0:ℝ),
      (1-Complex.exp (-(Complex.I*(theta:ℂ))*(t:ℂ)))*(↑(c*g t):ℂ)) =
      (c:ℂ) * ∫ x in Iio (0:ℝ),
        (1-Complex.exp (Complex.I*(↑(theta*x):ℂ)))*(↑((nu (Iio x)).toReal):ℂ) := by
    rw [← integral_const_mul]
    -- Reflect the positive tail variable to the negative axis.
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Iio]
    let f := (Iio (0:ℝ)).indicator (fun x : ℝ =>
      (c:ℂ)*((1-Complex.exp (Complex.I*(↑(theta*x):ℂ)))*(↑((nu (Iio x)).toReal):ℂ)))
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding f
    rw [← hneg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : 0 < x
    · have hnx : -x < 0 := neg_lt_zero.mpr hx
      simp [f,Set.indicator_of_mem,show x ∈ Ioi (0:ℝ) from hx,
        show -x ∈ Iio (0:ℝ) from hnx,g]
      ring
    · have hnx : ¬ -x < 0 := by linarith
      simp [f,Set.indicator_of_notMem,show x ∉ Ioi (0:ℝ) from hx,
        show -x ∉ Iio (0:ℝ) from hnx]
  rw [he]
  push_cast
  ring
