-- Prove2me | solution 1 for Noba2021.Bridges.levyTailConvolutionFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:39:10.094671+00:00
-- url     : https://prove2.me/submissions/5a1a80ec-3b78-4420-bcc4-3d6b48c81434

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_a9.hex_86.Thm_Noba2021_Bridges_compoundPoissonLawDominates
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal MeasureTheory
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (S : Set ℝ) (hS : MeasurableSet S) (hTail : ∀ z ∈ S, 1 ≤ |z|) :
    ∃ C D : Measure ℝ, IsProbabilityMeasure C ∧ IsProbabilityMeasure D ∧
      ENNReal.ofReal (Real.exp (-(M.ν S).toReal)) • M.ν.restrict S ≤ C ∧
      P.map (M.X 1) = C ∗ D := by
  let ν := M.ν
  let J := ν.restrict S
  let K := ν.restrict Sᶜ
  have hv : IsLevyMeasure ν := ⟨M.triplet.1,M.triplet.2.1⟩
  letI : IsFiniteMeasure J := ⟨by
    simp only [J,Measure.restrict_apply_univ]
    exact (measure_mono hTail).trans_lt (hv.measure_setOf_abs_ge_lt_top zero_lt_one)⟩
  have hK : IsLevyMeasure K := by
    refine ⟨?_,?_⟩
    · have h : K {0} ≤ ν {0} := Measure.restrict_le_self _
      rw [hv.1] at h
      exact nonpos_iff_eq_zero.mp h
    · exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hv.2
  obtain ⟨C,hC,hdom,hchC⟩ := Noba2021.Bridges.compoundPoissonLawDominates J
  obtain ⟨hSF,Λ,mΛ,Q,hQ,B,N,Xg,Xl,Xs,F',H⟩ :=
    Kyprianou.levyItoDecompositionCorrected (-M.γ) (NNReal.sqrt M.σ2) K hK
  letI : SigmaFinite K := hSF
  letI : MeasurableSpace Λ := mΛ
  letI : IsProbabilityMeasure Q := hQ
  let Y (t : ℝ≥0) (ω : Λ) := Xg t ω + Xl t ω + Xs t ω
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hLev,hchar⟩ := H
  have hL : IsLevyProcess Y Q := hLev
  have hYm : AEMeasurable (Y 1) Q := by
    have hh := (hL.stationary_increments 0 1).aemeasurable_fst
    change AEMeasurable (fun ω => Y (0+1) ω-Y 0 ω) Q at hh
    simpa only [zero_add,hL.start_zero,sub_zero] using hh
  let D := Q.map (Y 1)
  letI : IsProbabilityMeasure D := Measure.isProbabilityMeasure_map hYm
  letI : IsProbabilityMeasure C := hC
  have hx : Measurable (M.X 1) := (M.adapted 1).mono (F.le 1) le_rfl
  letI : IsProbabilityMeasure (P.map (M.X 1)) := Measure.isProbabilityMeasure_map hx.aemeasurable
  refine ⟨C,D,hC,inferInstance,?_,?_⟩
  · simpa only [J,ν,Measure.restrict_apply_univ] using hdom
  · apply Measure.ext_of_charFun
    funext ξ
    let j (z : ℝ) : ℂ := Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)
    let g (z : ℝ) : ℂ := levyCompensatedIntegrand ξ z
    have hg (z : ℝ) : g z = Complex.exp (Complex.I *((ξ*z : ℝ):ℂ))-1 -
        (if |z| < 1 then Complex.I *((ξ*z : ℝ):ℂ) else 0) := by
      have hh : (z:ℂ)*(ξ:ℂ)*Complex.I = Complex.I *((ξ*z : ℝ):ℂ) := by push_cast; ring
      by_cases hz : |z| < 1 <;> simp only [g,levyCompensatedIntegrand,hh,hz,if_pos,if_neg,if_true,if_false,mul_one,mul_zero,sub_zero]
    have hgi : Integrable g ν := (M.triplet.2.2.1 ξ).congr (Eventually.of_forall (fun z => (hg z).symm))
    have hj : Continuous j := by unfold j; fun_prop
    have hji : Integrable j J := (integrable_const (1:ℝ)).mono' hj.measurable.aestronglyMeasurable
      (Eventually.of_forall (fun z => by simp [j,Complex.norm_exp,Complex.mul_re,Complex.mul_im]))
    have hJ : (∫ z, g z ∂J) = charFun J ξ - (↑(J univ).toReal : ℂ) := by
      calc
        _ = ∫ z, j z-1 ∂J := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hS] with z hz
          rw [hg,if_neg (not_lt.mpr (hTail z hz)),sub_zero]
          change Complex.exp (Complex.I *((ξ*z : ℝ):ℂ))-1 = j z-1
          dsimp [j]
          congr 2
          push_cast
          ring
        _ = _ := by
          rw [integral_sub hji (integrable_const _),charFun_apply_real,integral_const,
            Measure.real_def,Complex.real_smul,mul_one]
    have hsplit : (∫ z, g z ∂ν) = (∫ z, g z ∂J)+(∫ z, g z ∂K) := by
      rw [← integral_add_measure hgi.restrict hgi.restrict,Measure.restrict_add_restrict_compl hS]
    have hactual : charFun (P.map (M.X 1)) ξ =
        Complex.exp (Complex.I*((M.γ*ξ : ℝ):ℂ) -
          (((M.σ2:ℝ)*ξ^2/2 : ℝ):ℂ) + ∫ z, g z ∂ν) := by
      rw [charFun_apply_real,integral_map hx.aemeasurable hj.measurable.aestronglyMeasurable]
      have h := M.triplet.2.2.2 1 ξ
      have he (z : ℝ) : j z = Complex.exp (Complex.I*((ξ*z : ℝ):ℂ)) := by
        dsimp [j]; congr 1; push_cast; ring
      simp_rw [he,← hg] at *
      simpa using h
    rw [hactual,hsplit,hJ,charFun_conv,hchC]
    have hchD : charFun D ξ =
        Complex.exp (Complex.I*((M.γ*ξ : ℝ):ℂ) -
          (((M.σ2:ℝ)*ξ^2/2 : ℝ):ℂ) + ∫ z, g z ∂K) := by
      simpa [D,Y,Kyprianou.Ch01.levyTripleExponent,g,NNReal.sq_sqrt] using hchar 1 ξ
    rw [hchD,← Complex.exp_add]
    congr 1
    ring
