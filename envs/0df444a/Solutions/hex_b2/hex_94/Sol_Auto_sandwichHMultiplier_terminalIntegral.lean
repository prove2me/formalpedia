-- Prove2me | solution 1 for Auto.sandwichHMultiplier_terminalIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:55:11.741782+00:00
-- url     : https://prove2.me/submissions/10fdb0e9-2e0f-4134-98f9-ca6c09ceac02

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_22.hex_d3.Thm_Auto_hMultiplier_vanishing_integral
public import Theorems.hex_a0.hex_21.Thm_Auto_aux_sandwichFactor_terminal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (z : RealVector γ.k) :
    (∫ p : RealVector γ.k,
      sandwichKernel γ (hMultiplier γ) i j (z + p, p)) = 0 := by
  classical
  let A : Fin γ.k → ℝ → ℝ := fun m p =>
    if m < i then gammaGaussian γ m j (z m + p, p) else
      if i < m then gammaGaussian γ m (j - 1) (z m + p, p) else
        hMultiplier γ i j (z m + p, p)
  have hsandwich (p : RealVector γ.k) :
      sandwichKernel γ (hMultiplier γ) i j (z + p, p) = ∏ m, A m (p m) := by
    let a : Fin γ.k → ℝ := fun m => gammaGaussian γ m j (z m + p m, p m)
    let b : Fin γ.k → ℝ := fun m => gammaGaussian γ m (j - 1) (z m + p m, p m)
    let c : Fin γ.k → ℝ := fun m => hMultiplier γ i j (z m + p m, p m)
    change
      (∏ m ∈ Finset.univ.filter (fun m => m < i), a m) * c i *
          ∏ m ∈ Finset.univ.filter (fun m => i < m), b m =
        ∏ m, A m (p m)
    symm
    change (∏ m, if m < i then a m else if i < m then b m else c m) = _
    exact aux_sandwichFactor_terminal i a b c
  have hcenter : (∫ p : ℝ, A i p) = 0 := by
    simpa [A] using hMultiplier_vanishing_integral γ i j (z i)
  calc
    (∫ p : RealVector γ.k,
        sandwichKernel γ (hMultiplier γ) i j (z + p, p)) =
        ∫ p : RealVector γ.k, ∏ m, A m (p m) := by
      apply integral_congr_ae
      filter_upwards [] with p
      exact hsandwich p
    _ = ∏ m, ∫ p : ℝ, A m p := by
      simpa only using MeasureTheory.integral_fintype_prod_volume_eq_prod A
    _ = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) hcenter
end Auto
