-- Prove2me | solution 1 for Noba2021.Bridges.bvPositiveDriftImmediatePassage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:39:14.29517+00:00
-- url     : https://prove2.me/submissions/9a117261-f275-4e79-b240-9b427237dfa8

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_e6.hex_89.Thm_Noba2021_Bridges_finiteVariationScaledJumpExponentLimit
import Theorems.hex_89.hex_19.Thm_Noba2021_Bridges_scaledPositiveLimitGivesRegularity
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (hDrift : 0 < M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)) :
    ∀ᵐ ω ∂P, firstAbove M.X 0 ω=0 := by
  let t (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+1)
  have ht (n : ℕ) : 0<t n := by unfold t; positivity
  have htC (n : ℕ) : (t n:ℝ)=1/((n:ℝ)+1) := by simp [t]
  have htr : Tendsto (fun n => (t n:ℝ)) atTop (𝓝 0) := by
    simp_rw [htC]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht₀ : Tendsto t atTop (𝓝 0) := NNReal.tendsto_coe.mp htr
  have ht' : Tendsto (fun n => (t n:ℝ)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htr,Eventually.of_forall (fun n => by exact_mod_cast ht n)⟩
  let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
  let Y (n : ℕ) (ω : Ω) : ℝ := M.X (t n) ω/(t n:ℝ)
  have hM (n : ℕ) : Measurable (M.X (t n)) := (M.adapted _).mono (F.le _) le_rfl
  have hYm (n : ℕ) : Measurable (Y n) := (hM n).div_const _
  let μ (n : ℕ) : ProbabilityMeasure ℝ := ⟨P.map (Y n),Measure.isProbabilityMeasure_map (hYm n).aemeasurable⟩
  let ζ : ProbabilityMeasure ℝ := ⟨Measure.dirac b,inferInstance⟩
  obtain ⟨hν,hχ⟩ := Noba2021.Bridges.bvUncompensatedMarginalChar M hBV hBig
  have hChar (n : ℕ) (ξ : ℝ) :
      charFun (μ n : Measure ℝ) ξ=charFun (P.map (M.X (t n))) (ξ/(t n:ℝ)) := by
    change charFun (P.map (Y n)) ξ=_
    rw [charFun_apply_real,charFun_apply_real,integral_map (hYm n).aemeasurable (by fun_prop),
      integral_map (hM n).aemeasurable (by fun_prop)]
    apply integral_congr_ae
    refine Eventually.of_forall (fun ω => ?_)
    dsimp only [Y]
    congr 1
    push_cast
    ring
  have hLim : Tendsto μ atTop (𝓝 ζ) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro ξ
    have H := (Noba2021.Bridges.finiteVariationScaledJumpExponentLimit M.ν hν ξ).comp ht'
    have hC := Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := Complex.I*((b*ξ:ℝ):ℂ))).add H)
    have hEq (n : ℕ) : charFun (μ n : Measure ℝ) ξ =
        Complex.exp (Complex.I*((b*ξ:ℝ):ℂ)+
          ((t n:ℝ):ℂ)*(∫ z, Complex.exp (Complex.I*((ξ*z/(t n:ℝ):ℝ):ℂ))-1 ∂M.ν)) := by
      rw [hChar,hχ,mul_add]
      congr 2
      · change ((t n:ℝ):ℂ)*(Complex.I*((b*(ξ/(t n:ℝ)):ℝ):ℂ))=_
        have H' : (t n:ℂ)≠0 := by exact_mod_cast (ht n).ne'
        push_cast
        field_simp [H'] <;> ring
      · congr 1
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by
          congr 3
          ring)
    have hDir : charFun (ζ:Measure ℝ) ξ=Complex.exp (Complex.I*((b*ξ:ℝ):ℂ)) := by
      change charFun (Measure.dirac b) ξ=_
      rw [charFun_dirac]
      congr 1
      change ((ξ*b:ℝ):ℂ)*Complex.I = Complex.I*((b*ξ:ℝ):ℂ)
      push_cast
      ring
    simp only [add_zero,Function.comp_def] at hC
    simpa only [hEq,hDir] using hC
  have hτ : IsStoppingTime F (firstAbove M.X 0) :=
    Noba2021.Bridges.adaptedStrictPassageStopping M M.X 0 M.adapted
      (M.levy.cadlag_ae.mono fun _ h t => (h t).1)
  exact Noba2021.Bridges.scaledPositiveLimitGivesRegularity P M.X (firstAbove M.X 0)
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl) rfl t ht ht₀ μ (fun _ => rfl) hM b hDrift hLim
