-- Prove2me | solution 1 for DirichletTransform.ContDiffNearStdSimplex.tangentDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:33.160852+00:00
-- url     : https://prove2.me/submissions/4b4c31b8-5d24-442c-80d2-397f2a4301bb

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace ContDiffNearStdSimplex
theorem _root_.solution {N : ℕ} {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex (N + 1) f) (j k : ι) :
    ContDiffNearStdSimplex N (stdSimplexTangentDeriv j k f) := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  refine ⟨U, hU, hsub, ?_⟩
  unfold stdSimplexTangentDeriv
  apply ContDiffOn.clm_apply (hf.fderiv_of_isOpen hU ?_) contDiffOn_const
  norm_num
end ContDiffNearStdSimplex
end DirichletTransform
