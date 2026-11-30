-- Prove2me | solution 1 for Auto.fourierDiagonalRealEven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:15:49.707116+00:00
-- url     : https://prove2.me/submissions/afe319e4-6fdd-4c9f-9698-2dd70ed909bf

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_96.hex_fb.Thm_Auto_aux_swapTwoLinearIsometry_apply
public import Theorems.hex_33.hex_a1.Thm_Auto_aux_fourier_conj_of_real
public import Theorems.hex_1d.hex_35.Thm_Auto_aux_fourier_diagonal_even_of_swap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (Psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2), Psi u = Psi (aux_swapTwo u)) :
    (∀ xi : ℝ, ∃ r : ℝ,
      FourierTransform.fourier (fun u => (Psi u : ℂ))
        (WithLp.toLp 2 ![xi, -xi]) = r) ∧
    ∀ xi : ℝ,
      FourierTransform.fourier (fun u => (Psi u : ℂ))
        (WithLp.toLp 2 ![-xi, xi]) =
      FourierTransform.fourier (fun u => (Psi u : ℂ))
        (WithLp.toLp 2 ![xi, -xi]) := by
  have hsym' : ∀ u, Psi u = Psi (aux_swapTwoLinearIsometry u) := by
    intro u
    rw [hsym u, aux_swapTwoLinearIsometry_apply]
  constructor
  · intro xi
    let p : ℂ := FourierTransform.fourier (fun u => (Psi u : ℂ))
      (WithLp.toLp 2 ![xi, -xi])
    have hneg : -(WithLp.toLp 2 ![xi, -xi] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![-xi, xi] := by
      ext i
      fin_cases i <;> simp
    have hconj : FourierTransform.fourier (fun u => (Psi u : ℂ))
        (WithLp.toLp 2 ![-xi, xi]) = starRingEnd ℂ p := by
      rw [← hneg]
      simpa [p] using aux_fourier_conj_of_real Psi (WithLp.toLp 2 ![xi, -xi])
    have heven : FourierTransform.fourier (fun u => (Psi u : ℂ))
        (WithLp.toLp 2 ![-xi, xi]) = p := by
      simpa [p] using aux_fourier_diagonal_even_of_swap Psi hsym' xi
    have hstar : p = starRingEnd ℂ p := heven.symm.trans hconj
    refine ⟨p.re, ?_⟩
    change p = (p.re : ℂ)
    apply Complex.ext
    · simp
    · have him : p.im = -p.im := by
        simpa using congrArg Complex.im hstar
      simp only [Complex.ofReal_im]
      linarith
  · exact aux_fourier_diagonal_even_of_swap Psi hsym'
end Auto
