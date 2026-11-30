-- Prove2me | solution 1 for Auto.aux_initialSmoothing_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:37.131905+00:00
-- url     : https://prove2.me/submissions/52f4ac71-c108-4408-86d5-4c4d9fbae3b6

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_ce.hex_21.Thm_Auto_aux_initialSmoothing_fourier_factor
public import Theorems.hex_44.hex_9b.Thm_Auto_aux_inner_vanishingDiagonalDirection
public import Theorems.hex_ab.hex_4d.Thm_Auto_aux_fourier_sub_euclidean_vanishing
public import Theorems.hex_15.hex_66.Thm_Auto_aux_vanishingDiagonalDirection_coords
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_f4.hex_22.Thm_Auto_aux_fourierReal_standardBumpRescale
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_0e.hex_0e.Thm_Auto_fourier_convolutionAlongVector
public import Theorems.hex_5b.hex_95.Thm_Auto_memW0_convolutionAlongVector


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (D : ReductionData) (hsupport : aux_frequencyDiagonalBound D) (j : ℤ) :
    aux_largeScaleSmoothing (D.kernel j) (D.a (j - 1)) = D.kernel j := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun z => (D.kernel j (z 0, z 1) : ℂ)
  let phi : ℝ → ℂ := fun q => (standardBumpRescale (D.a (j - 1)) q : ℂ)
  let conv : EuclideanSpace ℝ (Fin 2) → ℂ :=
    Auto.convolutionAlongVector f phi
      aux_vanishingDiagonalDirection
  have ha : 0 < D.a (j - 1) := aux_spacedSequence_pos D.a_spaced _
  have hfre : MemW0 (fun z : EuclideanSpace ℝ (Fin 2) => D.kernel j (z 0, z 1)) := by
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] RealPlane :=
      (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
    have hcomp : MemW0 (D.kernel j ∘ e) :=
      aux_memW0_comp_continuousLinearEquiv (D.kernel_memW0 j) e
    simpa [e, Function.comp_def] using hcomp
  have hf : MemW0 f := by
    simpa [f] using aux_memW0_complex_ofReal_vanishing _ hfre
  have hphire : MemW0 (standardBumpRescale (D.a (j - 1))) :=
    aux_standardBumpRescale_memW0 ha
  have hphi : MemW0 phi := by
    simpa [phi] using aux_memW0_complex_ofReal_vanishing _ hphire
  have hconv : MemW0 conv :=
    Auto.memW0_convolutionAlongVector hf hphi
      aux_vanishingDiagonalDirection
  have hfourier (xi : EuclideanSpace ℝ (Fin 2)) :
      FourierTransform.fourier conv xi = FourierTransform.fourier f xi := by
    calc
      FourierTransform.fourier conv xi =
          FourierTransform.fourier f xi * FourierTransform.fourier phi
            (inner ℝ aux_vanishingDiagonalDirection xi) :=
        Auto.fourier_convolutionAlongVector hf hphi
          aux_vanishingDiagonalDirection xi
      _ = aux_planeFourier (D.kernel j) xi *
          FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
            (D.a (j - 1) * (xi 0 + xi 1)) := by
        rw [show FourierTransform.fourier f xi = aux_planeFourier (D.kernel j) xi by rfl]
        rw [show phi = fun x : ℝ =>
              (standardBumpRescale (D.a (j - 1)) x : ℂ) by rfl]
        rw [← aux_fourierReal_eq_fourier,
          aux_fourierReal_standardBumpRescale _ ha,
          aux_inner_vanishingDiagonalDirection]
      _ = FourierTransform.fourier f xi := by
        exact aux_initialSmoothing_fourier_factor D hsupport j xi
  have hr : Continuous (fun z => f z - conv z) := hf.1.sub hconv.1
  have hrfint : Integrable f := aux_memW0_integrable_of_addHaar hf
  have hrcint : Integrable conv := aux_memW0_integrable_of_addHaar hconv
  have hrint : Integrable (fun z => f z - conv z) := hrfint.sub hrcint
  have hrhat (xi : EuclideanSpace ℝ (Fin 2)) :
      FourierTransform.fourier (fun z => f z - conv z) xi = 0 := by
    rw [aux_fourier_sub_euclidean_vanishing f conv hrfint hrcint xi, hfourier]
    ring
  have hrhatint : Integrable (FourierTransform.fourier (fun z => f z - conv z)) := by
    apply (integrable_zero _ _ volume).congr
    filter_upwards [] with xi
    exact (hrhat xi).symm
  have hrzero : (fun z => f z - conv z) = 0 := by
    rw [← hr.fourierInv_fourier_eq hrint hrhatint]
    have hzero : FourierTransform.fourier (fun z => f z - conv z) = 0 := by
      funext xi
      exact hrhat xi
    rw [hzero]
    funext z
    rw [Real.fourierInv_eq]
    simp
  funext v
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v.1, v.2]
  have hconv_eval : conv z =
      (aux_largeScaleSmoothing (D.kernel j) (D.a (j - 1)) v : ℂ) := by
    change (∫ q : ℝ,
      (D.kernel j ((z - q • aux_vanishingDiagonalDirection) 0,
        (z - q • aux_vanishingDiagonalDirection) 1) : ℂ) *
        (standardBumpRescale (D.a (j - 1)) q : ℂ)) = _
    change (∫ q : ℝ,
      (D.kernel j ((z - q • aux_vanishingDiagonalDirection) 0,
        (z - q • aux_vanishingDiagonalDirection) 1) : ℂ) *
        (standardBumpRescale (D.a (j - 1)) q : ℂ)) =
      ((∫ q : ℝ, D.kernel j (v.1 - q, v.2 - q) *
        standardBumpRescale (D.a (j - 1)) q : ℝ) : ℂ)
    calc
      (∫ q : ℝ,
        (D.kernel j ((z - q • aux_vanishingDiagonalDirection) 0,
          (z - q • aux_vanishingDiagonalDirection) 1) : ℂ) *
          (standardBumpRescale (D.a (j - 1)) q : ℂ)) =
          ∫ q : ℝ, ((D.kernel j (v.1 - q, v.2 - q) *
            standardBumpRescale (D.a (j - 1)) q : ℝ) : ℂ) := by
              apply integral_congr_ae
              filter_upwards [] with q
              rcases aux_vanishingDiagonalDirection_coords v q with ⟨h0, h1⟩
              rw [h0, h1]
              exact (Complex.ofReal_mul _ _).symm
      _ = ((∫ q : ℝ, D.kernel j (v.1 - q, v.2 - q) *
          standardBumpRescale (D.a (j - 1)) q : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (μ := volume)
          (f := fun q : ℝ => D.kernel j (v.1 - q, v.2 - q) *
            standardBumpRescale (D.a (j - 1)) q)
  have hz := congrFun hrzero z
  have hz' : f z = conv z := sub_eq_zero.mp hz
  have hcast : (D.kernel j v : ℂ) =
      (aux_largeScaleSmoothing (D.kernel j) (D.a (j - 1)) v : ℂ) := by
    calc
      (D.kernel j v : ℂ) = f z := by simp [f, z]
      _ = conv z := hz'
      _ = (aux_largeScaleSmoothing (D.kernel j) (D.a (j - 1)) v : ℂ) := hconv_eval
  exact_mod_cast hcast.symm
end Auto
