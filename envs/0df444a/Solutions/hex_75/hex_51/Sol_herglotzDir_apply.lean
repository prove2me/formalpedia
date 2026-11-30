-- Prove2me | solution 1 for herglotzDir_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:20.077899+00:00
-- url     : https://prove2.me/submissions/0c5e56c5-9f13-4d0f-bc70-abe8f68895d5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (a : CircFun) (z : ℂ) (x : AddCircle (2 * π)) :
    herglotzDir k a z x = a x * cexp (herglotzPhase k z x) := by
  simp only [herglotzDir, ContinuousMap.mul_apply]
  congr 1
  have := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x) (continuous_eval_const x)
    (herglotzPhase k z)
  simpa [Complex.exp_eq_exp_ℂ] using this
