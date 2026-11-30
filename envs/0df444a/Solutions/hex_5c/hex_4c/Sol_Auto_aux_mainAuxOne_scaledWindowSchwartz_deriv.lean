-- Prove2me | solution 1 for Auto.aux_mainAuxOne_scaledWindowSchwartz_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:47.184943+00:00
-- url     : https://prove2.me/submissions/a667c2b4-e5dd-49aa-bbd9-0ffd5cdef6c7

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_d3.hex_9b.Thm_Auto_aux_mainAuxOne_scaledWindowSchwartz_fourier

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryHypotheses psi) (t : ℝ) (ht : t ∈ Set.Icc 1 2) :
    ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (FourierTransform.fourier
          (fun x : ℝ => (aux_mainAuxOne_scaledWindowSchwartz psi t
            (lt_of_lt_of_le zero_lt_one ht.1) x : ℂ))) xi‖ ≤ 1 := by
  rcases hpsi with ⟨hsupp, hderiv⟩
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  let F : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))
  have hF : ContDiff ℝ 2 F := by
    let psiC : SchwartzMap ℝ ℂ :=
      SchwartzMap.postcompCLM Complex.ofRealCLM psi
    have hs : ContDiff ℝ 2 (FourierTransform.fourier psiC : ℝ → ℂ) :=
      (FourierTransform.fourier psiC).smooth 2
    have hpsiC : (psiC : ℝ → ℂ) = fun y : ℝ => (psi y : ℂ) := by
      funext y
      simp [psiC, SchwartzMap.postcompCLM_apply]
    rw [SchwartzMap.fourier_coe, hpsiC] at hs
    exact hs
  intro m hm xi
  have hFbound : ∀ q : ℕ, q < 3 → ∀ x : ℝ, ‖iteratedDeriv q F x‖ ≤ 1 := by
    intro q hq x
    exact hderiv q hq x
  have hformula :
      (fun z : ℝ => FourierTransform.fourier
        (fun x : ℝ => (aux_mainAuxOne_scaledWindowSchwartz psi t htpos x : ℂ)) z) =
        fun z => ((2 : ℝ) ^ (-2 : ℤ) : ℂ) * F (t * z) := by
    funext z
    exact aux_mainAuxOne_scaledWindowSchwartz_fourier psi t htpos z
  change ‖iteratedDeriv m
      (fun z : ℝ => FourierTransform.fourier
        (fun x : ℝ => (aux_mainAuxOne_scaledWindowSchwartz psi t htpos x : ℂ)) z) xi‖ ≤ 1
  rw [hformula, iteratedDeriv_const_mul_field]
  rw [show iteratedDeriv m (fun z : ℝ => F (t * z)) xi =
      t ^ m • iteratedDeriv m F (t * xi) by
        exact congrFun (iteratedDeriv_comp_const_smul
          (hF.of_le (by norm_cast; omega)) t) xi]
  rw [norm_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg htpos.le _)]
  have hcoef : ‖((2 : ℝ) ^ (-2 : ℤ) : ℂ)‖ = (2 : ℝ) ^ (-2 : ℤ) := by
    norm_num
  rw [hcoef]
  have hpow : t ^ m ≤ 4 := by
    have hpow' : t ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ htpos.le ht.2 m
    have hm2 : m ≤ 2 := by omega
    calc
      t ^ m ≤ (2 : ℝ) ^ m := hpow'
      _ ≤ 4 := by interval_cases m <;> norm_num
  have hc : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℤ) := by positivity
  calc
    (2 : ℝ) ^ (-2 : ℤ) * (t ^ m * ‖iteratedDeriv m F (t * xi)‖) ≤
        (2 : ℝ) ^ (-2 : ℤ) * (t ^ m * 1) := by
          gcongr
          exact hFbound m hm (t * xi)
    _ ≤ 1 := by
      have hscale : (2 : ℝ) ^ (-2 : ℤ) * t ^ m ≤ 1 := by
        calc
          (2 : ℝ) ^ (-2 : ℤ) * t ^ m ≤ (2 : ℝ) ^ (-2 : ℤ) * 4 := by
            gcongr
          _ = 1 := by norm_num
      nlinarith
end Auto
