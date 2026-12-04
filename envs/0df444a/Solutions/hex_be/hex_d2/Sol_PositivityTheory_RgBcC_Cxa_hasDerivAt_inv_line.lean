-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxa.hasDerivAt_inv_line
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T02:59:54.17053+00:00
-- url     : https://prove2.me/submissions/d763e6a7-2c53-445e-ba98-aabc9a4d486c

import Definitions.hex_ae.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ConjugateTransposeDerivatives_CfSandwich
import Definitions.hex_7c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffAdjugateEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxa
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem solution (X : Mat n) : HasDerivAt (fun t : ℝ => ((1 : Mat n) + t • X)⁻¹) (-X) 0 := by
  have hc : ContinuousAt (fun t : ℝ => ((1 : Mat n) + t • X)⁻¹) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => (1 : Mat n) + t • X) 0 := by fun_prop
    have h2 : ContinuousAt Inv.inv ((1 : Mat n) + (0:ℝ) • X) := by
      apply continuousAt_matrix_inv
      have := NormedRing.inverse_continuousAt (1 : ℂˣ)
      simpa using this
    exact ContinuousAt.comp (f := fun t : ℝ => (1 : Mat n) + t • X) h2 h1
  have hdet : ∀ᶠ t in nhds (0:ℝ), IsUnit ((1 : Mat n) + t • X).det := by
    have h1 : ContinuousAt (fun t : ℝ => ((1 : Mat n) + t • X).det) 0 := by fun_prop
    have h0 : ((1 : Mat n) + (0:ℝ) • X).det ≠ 0 := by simp
    filter_upwards [h1.eventually_ne h0] with t ht
    exact isUnit_iff_ne_zero.2 ht
  refine (hasDerivAt_iff_tendsto_slope).2 ?_
  have hlim : Filter.Tendsto (fun t : ℝ => -(((1 : Mat n) + t • X)⁻¹ * X)) (nhdsWithin 0 {0}ᶜ) (nhds (-X)) := by
    have : Filter.Tendsto (fun t : ℝ => -(((1 : Mat n) + t • X)⁻¹ * X)) (nhds 0) (nhds (-(((1 : Mat n) + (0:ℝ) • X)⁻¹ * X))) :=
      ((hc.tendsto.mul tendsto_const_nhds).neg)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hdet, self_mem_nhdsWithin] with t ht ht0
  have hinv : ((1 : Mat n) + t • X)⁻¹ * ((1 : Mat n) + t • X) = 1 := Matrix.nonsing_inv_mul _ ht
  rw [slope_def_module]
  simp only [zero_smul, add_zero, inv_one, sub_zero]
  have ht0' : t ≠ 0 := ht0
  have key : ((1 : Mat n) + t • X)⁻¹ - 1 = -(t • (((1 : Mat n) + t • X)⁻¹ * X)) := by
    have e : ((1 : Mat n) + t • X)⁻¹ - 1 = ((1 : Mat n) + t • X)⁻¹ - ((1 : Mat n) + t • X)⁻¹ * ((1 : Mat n) + t • X) := by rw [hinv]
    rw [e, mul_add, mul_one, Matrix.mul_smul]; abel
  rw [key, smul_neg, smul_smul, inv_mul_cancel₀ ht0', one_smul]
