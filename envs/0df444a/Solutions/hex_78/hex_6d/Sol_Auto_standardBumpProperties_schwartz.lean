-- Prove2me | solution 1 for Auto.standardBumpProperties_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:14:38.652075+00:00
-- url     : https://prove2.me/submissions/037660a5-c2da-4315-87dd-03d35e46267f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4b.hex_38.Thm_Auto_aux_continuous_standardBumpFinite
public import Theorems.hex_da.hex_42.Thm_Auto_aux_standardBumpFinite_tendstoUniformly
public import Theorems.hex_fd.hex_0f.Thm_Auto_aux_integrable_standardBump
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    ∃ Phi : SchwartzMap ℝ ℂ, ∀ x : ℝ, Phi x = (standardBump x : ℂ) := by
  let f : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
  obtain ⟨_, hsupport, _⟩ := standardBumpProperties_fourierShape
  have htsupport : tsupport f ⊆ Set.Icc (-1 : ℝ) 1 := by
    change tsupport (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) 1
    exact closure_minimal hsupport isClosed_Icc
  have hcompact : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure htsupport
  have hcontDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) f := by
    simpa only [f] using aux_standardBumpComplex_fourier_contDiff
  let H : SchwartzMap ℝ ℂ := hcompact.toSchwartzMap hcontDiff
  let Phi : SchwartzMap ℝ ℂ := FourierTransformInv.fourierInv H
  refine ⟨Phi, ?_⟩
  have hcont : Continuous (fun x : ℝ => (standardBump x : ℂ)) := by
    exact Complex.continuous_ofReal.comp
      (aux_standardBumpFinite_tendstoUniformly.continuous
        (Filter.Frequently.of_forall fun n => aux_continuous_standardBumpFinite n))
  have hint : Integrable (fun x : ℝ => (standardBump x : ℂ)) :=
    aux_integrable_standardBump.ofReal
  have hFint : Integrable f :=
    hcontDiff.continuous.integrable_of_hasCompactSupport hcompact
  have hinv : FourierTransformInv.fourierInv f = fun x : ℝ => (standardBump x : ℂ) :=
    hcont.fourierInv_fourier_eq hint hFint
  intro x
  change (FourierTransformInv.fourierInv H) x = (standardBump x : ℂ)
  rw [SchwartzMap.fourierInv_coe]
  change FourierTransformInv.fourierInv f x = (standardBump x : ℂ)
  exact congrFun hinv x
end Auto
