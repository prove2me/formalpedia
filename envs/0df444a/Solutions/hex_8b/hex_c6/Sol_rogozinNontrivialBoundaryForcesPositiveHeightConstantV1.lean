-- Prove2me | solution 1 for rogozinNontrivialBoundaryForcesPositiveHeightConstantV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:58:24.914842+00:00
-- url     : https://prove2.me/submissions/a3f431cd-c294-41f4-830c-a9e1109ec149

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Classical

private theorem rbPositiveLadder
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : NNReal → Set Ω) (H : NNReal → Ω → ℝ)
    (a : ℝ) (k : ℝ → ℂ) (ha : 0 ≤ a)
    (hNonzero : ∃ ξ, k ξ ≠ 0)
    (hHeight : ∀ t : NNReal, ∀ᵐ w ∂P, 0 ≤ H t w)
    (hReal : ∀ t : NNReal, (∫ w, if w ∈ A t then Real.exp (-H t w) else 0 ∂P) =
      Real.exp (-(t : ℝ)*a))
    (hComplex : ∀ t : NNReal, ∀ ξ : ℝ,
      (∫ w, if w ∈ A t then Complex.exp (Complex.I * (ξ : ℂ) * (H t w : ℂ)) else 0 ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ)*k ξ)) : 0 < a := by
  by_contra hn
  have ha0 : a = 0 := le_antisymm (le_of_not_gt hn) ha
  obtain ⟨ξ,hξ⟩ := hNonzero
  apply hξ
  symm
  apply complexExponentialSemigroupParameterUniqueV1
  intro r hr
  let t := r.toNNReal
  let f (w : Ω) := if w ∈ A t then Real.exp (-H t w) else 0
  have hIf : (∫ w, f w ∂P) = 1 := by simpa [f, ha0] using hReal t
  have hf : Integrable f P := by
    by_contra h
    rw [integral_undef h] at hIf
    norm_num at hIf
  have hs : ∀ᵐ w ∂P, 0 ≤ 1 - f w := by
    filter_upwards [hHeight t] with w hw
    by_cases hA : w ∈ A t
    · simp only [f,hA, if_true, sub_nonneg]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
    · simp [f,hA]
  have hInt : (∫ w, 1-f w ∂P) = 0 := by
    rw [integral_sub (integrable_const _) hf, integral_const, hIf]
    simp
  have hh := (integral_eq_zero_iff_of_nonneg_ae hs ((integrable_const (1 : ℝ)).sub hf)).mp hInt
  have hAH : ∀ᵐ w ∂P, w ∈ A t ∧ H t w = 0 := by
    filter_upwards [hh] with w hw
    change 1-f w = 0 at hw
    by_cases hm : w ∈ A t
    · have hf1 : Real.exp (-H t w) = Real.exp 0 := by
        simp only [f,hm,if_true] at hw
        rw [Real.exp_zero]
        linarith
      exact ⟨hm, neg_eq_zero.mp (Real.exp_injective hf1)⟩
    · simp [f,hm] at hw
  have hC := hComplex t ξ
  have he : (∫ w, if w ∈ A t then Complex.exp (Complex.I * (ξ : ℂ) * (H t w : ℂ)) else 0 ∂P) = 1 := by
    calc
      _ = ∫ _w : Ω, (1 : ℂ) ∂P := by
        apply integral_congr_ae
        filter_upwards [hAH] with w hw
        simp [hw.1,hw.2]
      _ = _ := by simp
  rw [he] at hC
  simpa [t, Real.coe_toNNReal _ hr] using hC

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (k : ℂ → ℂ → ℂ)
    (hK : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a*(↑((t.untopD 0:NNReal):ℝ):ℂ) +
          b*(↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ)*k a b))
    (hNonzero : ∃ ξ : ℝ, k 0 (-(Complex.I*(ξ:ℂ))) ≠ 0) :
    0 < (k 0 1).re := by
  let τ (r : NNReal) (w : Ω) := inverseLocalTime L r w
  let H (r : NNReal) (w : Ω) := runningMaximum X ((τ r w).untopD 0) w
  let A (r : NNReal) := {w | τ r w ≠ ⊤}
  let Fv (r : NNReal) (w : Ω) := if w ∈ A r then Real.exp (-(H r w)) else 0
  have hH (r : NNReal) : ∀ᵐ w ∂P, 0 ≤ H r w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hpath
    let t := (τ r w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun s => X s w) (fun s => (hpath s).1) (fun s => by
        rcases (hpath s).2 with (rfl | h)
        · exact ⟨X 0 w,by simp⟩
        · exact h) t
    have hBound : BddAbove ((fun s => X s w) '' Icc 0 t) :=
      ⟨b,fun y ⟨s,hs,hy⟩ => hy ▸ hb ⟨⟨s,hs⟩,rfl⟩⟩
    change 0 ≤ runningMaximum X t w
    rw [← h0]
    exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hF (r : NNReal) : (∫ w, Fv r w ∂P) = Real.exp (-(r:ℝ)*(k 0 1).re) := by
    have h := hK 0 1 (by simp) (by simp) r
    have hEq : (∫ w, (Fv r w : ℂ) ∂P) = Complex.exp (-(↑(r:ℝ):ℂ)*k 0 1) := by
      rw [← h]
      apply integral_congr_ae
      filter_upwards [] with w
      by_cases ht : inverseLocalTime L r w = ⊤ <;> simp [Fv,A,H,τ,ht,Complex.ofReal_exp]
    rw [integral_complex_ofReal] at hEq
    have hNorm := congrArg (fun z : ℂ => ‖z‖) hEq
    have hI : 0 ≤ ∫ w, Fv r w ∂P := integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun w => by unfold Fv; split_ifs <;> positivity))
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hI,Complex.norm_exp,
      Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero] using hNorm
  have hFi : Integrable (Fv 1) P := by
    by_contra h
    have hF1 := hF 1
    rw [integral_undef h] at hF1
    exact (Real.exp_ne_zero _) hF1.symm
  have hFLe : ∀ᵐ w ∂P, Fv 1 w ≤ 1 := by
    filter_upwards [hH 1] with w hw
    unfold Fv
    split_ifs
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
    · norm_num
  have hLe : (∫ w, Fv 1 w ∂P) ≤ 1 := by
    simpa using integral_mono_ae hFi (integrable_const (1:ℝ)) hFLe
  have h0 : 0 ≤ (k 0 1).re := by
    rw [hF,NNReal.coe_one,neg_one_mul,Real.exp_le_one_iff,neg_nonpos] at hLe
    exact hLe
  have hF' (r : NNReal) : (∫ w, @ite ℝ (w ∈ A r) (Classical.propDecidable (w ∈ A r))
      (Real.exp (-H r w)) 0 ∂P) = Real.exp (-(r:ℝ)*(k 0 1).re) := by
    calc
      _ = ∫ w, Fv r w ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun w => by
          by_cases hw : w ∈ A r <;> simp [Fv, hw]
      _ = _ := hF r
  apply rbPositiveLadder P A H ((k 0 1).re)
    (fun ξ : ℝ => k 0 (-(Complex.I*(ξ:ℂ)))) h0 hNonzero hH hF' 
  intro r ξ
  have h := hK 0 (-(Complex.I*(ξ:ℂ))) (by simp) (by simp) r
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with w
  by_cases ht : inverseLocalTime L r w = ⊤ <;> simp [A,H,τ,ht]
