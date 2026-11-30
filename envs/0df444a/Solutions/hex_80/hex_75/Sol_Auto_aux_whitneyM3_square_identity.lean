-- Prove2me | solution 1 for Auto.aux_whitneyM3_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:11.635559+00:00
-- url     : https://prove2.me/submissions/bcccfaa2-15c2-4c97-bc5a-c38e88d913b1

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_dd.hex_1f.Thm_Auto_aux_windowRescale_integrable
public import Theorems.hex_33.hex_1e.Thm_Auto_aux_fourier_sub_of_integrable
public import Theorems.hex_e2.hex_35.Thm_Auto_aux_windowRescale_fourier
public import Theorems.hex_6a.hex_c9.Thm_Auto_aux_planeRescale_fourierPlane
public import Theorems.hex_3b.hex_60.Thm_Auto_aux_whitney_rawPhiJIdentity
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 psi : SchwartzMap ℝ ℝ) (Psi : WhitneyKernelData)
    (hpsi : ∀ z : ℝ,
      FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) z ^ 2 =
        2 * (FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ))
              ((2 : ℝ) ^ (-5 : ℤ) * z) -
          FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ))
              ((2 : ℝ) ^ (5 : ℤ) * z)) ^ 2 -
          FourierTransform.fourier
            (fun x : EuclideanSpace ℝ (Fin 2) => (Psi.kernel_schwartz x : ℂ))
            (WithLp.toLp 2 ![z, -z]))
    (j : ℤ) (xi : ℝ) :
    aux_fourierReal (aux_windowRescale psi (a j)) xi ^ 2 =
      2 * aux_fourierReal
        (fun x => aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
          aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) xi ^ 2 -
        aux_fourierPlane (aux_planeRescale (a j) Psi.kernel) (xi, -xi) := by
  have ht : 0 < a j := (ha j).1
  have ht0 : 0 < (2 : ℝ) ^ (-5 : ℤ) * a j := by positivity
  have ht1 : 0 < (2 : ℝ) ^ (5 : ℤ) * a j := by positivity
  have hp : aux_fourierReal (aux_windowRescale psi (a j)) xi =
      aux_fourierReal psi (a j * xi) := by
    rw [aux_fourierReal_eq_fourier,
      aux_windowRescale_fourier (a j) ht psi xi,
      ← aux_fourierReal_eq_fourier psi]
  have hf : aux_fourierReal
      (fun x => aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
        aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) xi =
      aux_fourierReal phi0 ((2 : ℝ) ^ (-5 : ℤ) * (a j * xi)) -
        aux_fourierReal phi1 ((2 : ℝ) ^ (5 : ℤ) * (a j * xi)) := by
    rw [aux_fourierReal_eq_fourier,
      aux_fourier_sub_of_integrable _ _
        (aux_windowRescale_integrable phi0 _ ht0)
        (aux_windowRescale_integrable phi1 _ ht1) xi,
      aux_windowRescale_fourier _ ht0 phi0 xi,
      aux_windowRescale_fourier _ ht1 phi1 xi,
      ← aux_fourierReal_eq_fourier phi0,
      ← aux_fourierReal_eq_fourier phi1]
    congr 2 <;> ring
  have hK : aux_fourierPlane (aux_planeRescale (a j) Psi.kernel) (xi, -xi) =
      aux_fourierPlane Psi.kernel (a j * xi, -(a j * xi)) := by
    rw [aux_planeRescale_fourierPlane (a j) ht Psi.kernel]
    congr 1
    ext <;> dsimp ; ring
  have hraw := aux_whitney_rawPhiJIdentity phi0 phi1 Psi psi hpsi (a j * xi)
  rw [hp, hraw, ← hf, ← hK]
end Auto
