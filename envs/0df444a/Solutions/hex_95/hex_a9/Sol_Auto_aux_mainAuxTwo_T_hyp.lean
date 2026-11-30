-- Prove2me | solution 1 for Auto.aux_mainAuxTwo_T_hyp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:48.666309+00:00
-- url     : https://prove2.me/submissions/339e8131-7a93-41be-9703-470c7dbfae1d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_d1.hex_24.Thm_Auto_aux_mainAuxTwo_T_cast_eq
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset
public import Theorems.hex_af.hex_5f.Thm_Auto_fourierDerivativeMul


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryTwoHypotheses psi) :
    aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_T (fun x : ℝ ↦ psi x)) := by
  have hTderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (FourierTransform.fourier
        (fun x : ℝ ↦
          ((Auto.aux_T
            (fun y : ℝ ↦ (psi y : ℝ)) : ℝ → ℝ) x : ℂ))) xi‖ ≤ 1 := by
    intro m hm xi
    rw [aux_mainAuxTwo_T_cast_eq psi]
    exact hpsi.2 m hm xi
  refine ⟨?_, hTderiv⟩
  let F : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))
  have hFsupp : Function.support F ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) := by
    simpa [F, aux_mainAuxiliaryTwoHypotheses, aux_mainAuxiliaryHypotheses,
      aux_mainAuxiliaryFourierHypotheses] using hpsi.1.1
  have hannulus_closed : IsClosed
      (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2)) := by
    unfold Auto.aux_annulusOne
    exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  have hFtsupp : tsupport F ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) :=
    closure_minimal hFsupp hannulus_closed
  have hderivSupp : Function.support (iteratedDeriv 1 F) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) :=
    (subset_tsupport _).trans
      ((Auto.aux_tsupport_iteratedDeriv_subset F 1).trans
        hFtsupp)
  intro xi hxi
  apply hderivSupp
  apply Function.mem_support.mpr
  intro hzero
  apply hxi
  let psiC : SchwartzMap ℝ ℂ :=
    psi.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hpsiC : (psiC : ℝ → ℂ) = fun x : ℝ ↦ (psi x : ℂ) := by
    funext x
    simp [psiC, SchwartzMap.postcompCLM_apply]
  have hformula :
      FourierTransform.fourier
        (Auto.aux_T (fun x : ℝ ↦ (psi x : ℂ))) xi =
        -((xi : ℂ) * iteratedDeriv 1 F xi) := by
    unfold F
    rw [← hpsiC]
    change FourierTransform.fourier
      (Auto.aux_T (fun x : ℝ ↦ psiC x)) xi = _
    simpa [F] using
      (Auto.fourierDerivativeMul psiC 0 xi)
  rw [aux_mainAuxTwo_T_cast_eq psi, hformula, hzero]
  simp
end Auto
