-- Prove2me | solution 1 for Auto.aux_gammaGaussian_fourier_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:27.906389+00:00
-- url     : https://prove2.me/submissions/5b056193-e203-41e2-9d1e-56b165afe0c4

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1e.hex_48.Thm_Auto_aux_fourierPlane_twoDimensionalGaussian_zero
public import Theorems.hex_54.hex_46.Thm_Auto_aux_fourierPlane_twoDimensionalGaussian_one
public import Theorems.hex_8c.hex_9d.Thm_Auto_aux_gaussian_mul_diag
public import Theorems.hex_34.hex_46.Thm_Auto_aux_gaussian_wOne_diag
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (ξ : ℝ) :
    aux_fourierPlane (gammaGaussian γ i j) (ξ, -ξ) =
      if _h : γ.orientation i = 0 then
        (Auto.gaussian
          (Real.sqrt ((γ.scales i 0 j) ^ 2 + (γ.scales i 1 j) ^ 2) * ξ) : ℂ)
      else
        (Auto.gaussian
          (Real.sqrt 2 * γ.scales i 1 j * ξ) : ℂ) := by
  have horient : γ.orientation i = 0 ∨ γ.orientation i = 1 := by
    have hfin (u : Fin 2) : u = 0 ∨ u = 1 := by
      fin_cases u <;> simp
    exact hfin (γ.orientation i)
  rcases horient with hzero | hone
  · rw [dif_pos hzero]
    have hq : ∀ r, 0 < γ.scales i r j := fun r =>
      aux_spacedSequence_pos (γ.scales_spaced i r) j
    rw [gammaGaussian, hzero,
      aux_fourierPlane_twoDimensionalGaussian_zero
        (fun r => γ.scales i r j) hq ξ (-ξ)]
    exact aux_gaussian_mul_diag _ _ _
  · rw [dif_neg (by omega)]
    have hq : ∀ r, 0 < γ.scales i r j := fun r =>
      aux_spacedSequence_pos (γ.scales_spaced i r) j
    rw [gammaGaussian, hone,
      aux_fourierPlane_twoDimensionalGaussian_one
        (fun r => γ.scales i r j) hq ξ (-ξ)]
    have hzero : Auto.gaussian
        (γ.scales i 0 j * ((ξ + -ξ) / Real.sqrt 2)) = 1 := by
      simp [Auto.gaussian]
    rw [hzero]
    norm_num
    exact_mod_cast aux_gaussian_wOne_diag (γ.scales i 1 j) ξ
end Auto
