-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.condExp_brownian_cell_mul_increment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:40:17.239064+00:00
-- url     : https://prove2.me/submissions/1396589d-2834-44c9-9d55-c802b1f9f40d

import Definitions.hex_00.hex_62.Def_LevyStochCalc_Driver_CellConditionalIsometry_F000
import Definitions.hex_82.hex_8f.Def_LevyStochCalc_Driver_CellOrthogonality_F000
import Definitions.hex_4c.hex_7e.Def_LevyStochCalc_Ito_SecondMomentQuadratic_F000
import Definitions.hex_70.hex_a1.Def_LevyStochCalc_Ito_SecondMomentQuadratic_F001
import Theorems.hex_ee.hex_ab.Thm_LevyStochCalc_Brownian_Ito_lintegral_sq_indIoc_lt_top
import Theorems.hex_91.hex_97.Thm_LevyStochCalc_Brownian_Ito_mul_stochasticIntegralBrownian_indIoc
import Theorems.hex_74.hex_ce.Thm_LevyStochCalc_Brownian_Ito_progressivelyMeasurable_mul_indIoc
import Theorems.hex_2b.hex_de.Thm_LevyStochCalc_Brownian_Ito_stochasticIntegralBrownian_indIoc
import Theorems.hex_92.hex_ae.Thm_LevyStochCalc_Brownian_Ito_stochasticIntegralBrownian_indicator_Ioc
import Theorems.hex_82.hex_12.Thm_LevyStochCalc_Ito_Picard_lintegral_sq_setIntegral_le
import Theorems.hex_a7.hex_07.Thm_LevyStochCalc_Ito_SecondMoment_integral_mul_stochasticIntegralBrownian
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace LevyStochCalc.Brownian.Ito
universe u
variable {Ω : Type u} [MeasurableSpace Ω]
end LevyStochCalc.Brownian.Ito
namespace LevyStochCalc.Driver
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
namespace LevyDriver
open LevyStochCalc.Brownian.Ito (indIoc)
variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
section BrownianCell
variable {H K : Ω → ℝ → ℝ}
theorem _root_.solution
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ) {i : Fin d}
    (hHm : Measurable (Function.uncurry H))
    (hHp : Probability.ProgressivelyMeasurable ℱ H)
    (hHs : ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    P[fun ω =>
        (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
          - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
        * ((D.W.W i).W b ω - (D.W.W i).W a ω) | ℱ a]
      =ᵐ[P] P[fun ω => ∫ s in Set.Ioc a b, H ω s ∂volume | ℱ a] := by
  have hb : (0 : ℝ) < b := ha.trans_lt hab
  have hIm : Measurable (Function.uncurry (indIoc Ω a b)) :=
    Brownian.Ito.measurable_uncurry_indIoc a b
  have hIp : Probability.ProgressivelyMeasurable ℱ (indIoc Ω a b) :=
    Brownian.Ito.progressivelyMeasurable_indIoc_of_nonneg ℱ ha hab
  have hIq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖indIoc Ω a b ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ :=
    fun T hT => Brownian.Ito.lintegral_sq_indIoc_lt_top P a b T hT
  have hHm' : Measurable (Function.uncurry fun ω s => indIoc Ω a b ω s * H ω s) :=
    Brownian.Ito.measurable_uncurry_indicator_Ioc_mul H hHm a b
  have hHp' : Probability.ProgressivelyMeasurable ℱ fun ω s => indIoc Ω a b ω s * H ω s :=
    Brownian.Ito.progressivelyMeasurable_indicator_Ioc_mul ℱ H hHp a b
  have hHq' : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖indIoc Ω a b ω s * H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ :=
    Brownian.Ito.lintegral_sq_indicator_Ioc_mul_lt_top (P := P) H hHs a b
  have hlocH : Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
        (fun ω s => indIoc Ω a b ω s * H ω s) hHm' hHp' hHq' b
      =ᵐ[P] fun ω =>
        Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
          - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω := by
    have h := Brownian.Ito.stochasticIntegralBrownian_indicator_Ioc (D.W.W i) ℱ (hcoord i)
      H hHm hHp hHs ha hab hHm' hHp' hHq' hb
    rw [min_self, min_eq_left hab.le] at h
    exact h
  have hincr : Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
        (indIoc Ω a b) hIm hIp hIq b
      =ᵐ[P] fun ω => (D.W.W i).W b ω - (D.W.W i).W a ω := by
    have h := Brownian.Ito.stochasticIntegralBrownian_indIoc (D.W.W i) ℱ (hcoord i) ha hab
      hIm hIp hIq hb.le
    rw [min_self, min_eq_left hab.le] at h
    exact h
  have hmemH : MemLp (fun ω =>
      Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
        - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
      2 P :=
    (Brownian.Ito.stochasticIntegralBrownian_memLp (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b).sub
      (Brownian.Ito.stochasticIntegralBrownian_memLp (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a)
  have hmemI : MemLp (fun ω => (D.W.W i).W b ω - (D.W.W i).W a ω) 2 P :=
    (Brownian.Ito.stochasticIntegralBrownian_memLp (D.W.W i) ℱ (hcoord i) (indIoc Ω a b)
      hIm hIp hIq b).ae_eq hincr
  have hgint : Integrable (fun ω =>
      (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
        - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
      * ((D.W.W i).W b ω - (D.W.W i).W a ω)) P := hmemH.integrable_mul hmemI
  have hfmeas : AEStronglyMeasurable (fun ω => ∫ s in Set.Ioc a b, H ω s ∂volume) P :=
    ((hHp.stronglyMeasurable_setIntegral measurableSet_Ioc Set.Ioc_subset_Iic_self
      volume).mono (ℱ.le b)).aestronglyMeasurable
  have hfsq : ∫⁻ ω, (‖∫ s in Set.Ioc a b, H ω s ∂volume‖₊ : ℝ≥0∞) ^ 2 ∂P < ⊤ := by
    have hle := Ito.Picard.lintegral_sq_setIntegral_le (P := P)
      (f := fun ω s => indIoc Ω a b ω s * H ω s) hHm' hb.le (hHq' b hb)
    simp_rw [setIntegral_Icc_indIoc_mul (H := H) ha] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hHq' b hb))
  have hfint : Integrable (fun ω => ∫ s in Set.Ioc a b, H ω s ∂volume) P :=
    (Brownian.Ito.memLp_two_of_lintegral_sq_lt_top hfmeas hfsq).integrable (by norm_num)
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) hfint
    (fun S _ _ => integrable_condExp.integrableOn) (fun S hS _ => ?_)
    MeasureTheory.stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (ℱ.le a) hgint hS]
  set V : Ω → ℝ := S.indicator fun _ => (1 : ℝ) with hVdef
  have hV1 : ∀ ω, |V ω| ≤ 1 := by
    intro ω
    by_cases hω : ω ∈ S <;>
      simp [hVdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
  have hVb : ∃ M : ℝ, ∀ ω, |V ω| ≤ M := ⟨1, hV1⟩
  have hVm : Measurable V :=
    (measurable_const : Measurable fun _ : Ω => (1 : ℝ)).indicator (ℱ.le a S hS)
  have hVa : StronglyMeasurable[ℱ a] V := stronglyMeasurable_const.indicator hS
  have hvm : Measurable (Function.uncurry fun ω s => V ω * indIoc Ω a b ω s * H ω s) :=
    ((hVm.comp measurable_fst).mul hIm).mul hHm
  have hvp : Probability.ProgressivelyMeasurable ℱ
      fun ω s => V ω * indIoc Ω a b ω s * H ω s :=
    (Brownian.Ito.progressivelyMeasurable_mul_indIoc ℱ ha hab hVb hVm hVa).mul hHp
  have hvq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖V ω * indIoc Ω a b ω s * H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
    intro T hT
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => ?_) (hHs T hT)
    exact Brownian.Ito.nnnorm_sq_mul_indIoc_mul_le (H := H) (V := fun ω _ => V ω)
      (fun ω _ => hV1 ω) a b ω s
  have hpull := Brownian.Ito.mul_stochasticIntegralBrownian_indIoc (D.W.W i) ℱ (hcoord i)
    ha hab hVb hVm hVa H hHm hHp hHs hHm' hHp' hHq' hvm hvp hvq hb
  have hpol := Ito.SecondMoment.integral_mul_stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
    hvm hvp hvq hIm hIp hIq hb
  rw [← MeasureTheory.integral_indicator (ℱ.le a S hS),
    ← MeasureTheory.integral_indicator (ℱ.le a S hS)]
  have hleft : ∫ ω, S.indicator (fun ω =>
        (Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs b ω
          - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) H hHm hHp hHs a ω)
        * ((D.W.W i).W b ω - (D.W.W i).W a ω)) ω ∂P
      = ∫ ω, Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
            (fun ω s => V ω * indIoc Ω a b ω s * H ω s) hvm hvp hvq b ω
          * Brownian.Ito.stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i)
            (indIoc Ω a b) hIm hIp hIq b ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hlocH, hincr, hpull] with ω e1 e2 e3
    rw [← e3, e1, e2]
    by_cases hω : ω ∈ S <;>
      simp [hVdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
  rw [hleft, hpol]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  show ∫ s in Set.Icc (0 : ℝ) b, V ω * indIoc Ω a b ω s * H ω s * indIoc Ω a b ω s ∂volume
      = S.indicator (fun x => ∫ s in Set.Ioc a b, H x s ∂volume) ω
  rw [setIntegral_Icc_mul_indIoc_mul (H := H) (V := V) ha ω]
  by_cases hω : ω ∈ S <;>
    simp [hVdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
end BrownianCell
end LevyDriver
end LevyStochCalc.Driver
