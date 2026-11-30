-- Prove2me | solution 1 for Auto.aux_thetaDecay_phi0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:23.398914+00:00
-- url     : https://prove2.me/submissions/b887790b-3669-4602-b67f-c6ee70ddefc4

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_74.hex_d5.Thm_Auto_aux_fourierProfile_decay_pos
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_one : 1 ≤ N) (hN_three : N ≤ 3) (u : ℝ) :
    |b.phi0 u| ≤ (2 : ℝ) ^ (N + 2) * C_uniPair * bracketBump u ^ N := by
  let g : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (b.phi0 x : ℂ))
  have hwin : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
  have hgCont : ContDiff ℝ N g := by
    let phiC : SchwartzMap ℝ ℂ :=
      b.phi0.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    have hs : ContDiff ℝ N (FourierTransform.fourier phiC : ℝ → ℂ) :=
      (FourierTransform.fourier phiC).smooth N
    have hphiC : (phiC : ℝ → ℂ) = fun x : ℝ => (b.phi0 x : ℂ) := by
      funext x
      simp [phiC, SchwartzMap.postcompCLM_apply]
    rw [SchwartzMap.fourier_coe, hphiC] at hs
    exact hs
  have hgsupp : tsupport g ⊆ Set.Icc (-1 : ℝ) 1 := by
    dsimp [g]
    exact closure_minimal hwin.2.2.1 isClosed_Icc
  have hgcompact : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hgsupp
  have hNwindow : N ≤ N_uniPair := by
    simpa [N_uniPair] using hN_three
  have hgprofile : ∀ k : ℕ, k ≤ N → ∀ xi : ℝ,
      ‖iteratedDeriv k g xi‖ ≤ C_uniPair := by
    intro k hk xi
    by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
    · exact hwin.2.2.2.2 xi hxi k (hk.trans hNwindow)
    · have hderivSupp : Function.support (iteratedDeriv k g) ⊆ Set.Icc (-1 : ℝ) 1 :=
        (subset_tsupport _).trans
          ((Auto.aux_tsupport_iteratedDeriv_subset g k).trans
            hgsupp)
      have hzero : iteratedDeriv k g xi = 0 := by
        apply Function.notMem_support.mp
        intro hxiSupp
        exact hxi (hderivSupp hxiSupp)
      rw [hzero, norm_zero]
      norm_num [C_uniPair]
  have hphiCont : Continuous (fun x : ℝ => (b.phi0 x : ℂ)) :=
    Complex.ofRealCLM.continuous.comp b.phi0.continuous
  have hphiInt : Integrable (fun x : ℝ => (b.phi0 x : ℂ)) :=
    b.phi0.integrable.ofReal
  have hgInt : Integrable g :=
    hgCont.continuous.integrable_of_hasCompactSupport hgcompact
  have hinv : FourierTransformInv.fourierInv g = fun x : ℝ => (b.phi0 x : ℂ) := by
    dsimp [g]
    exact hphiCont.fourierInv_fourier_eq hphiInt hgInt
  have hdecay :=
    Auto.aux_fourierProfile_decay_pos N hN_one
      g C_uniPair (by norm_num [C_uniPair]) hgCont hgsupp hgprofile u
  rw [hinv, Complex.norm_real, Real.norm_eq_abs] at hdecay
  exact hdecay
end Auto
