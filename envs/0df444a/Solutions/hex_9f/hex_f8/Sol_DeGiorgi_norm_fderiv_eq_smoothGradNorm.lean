-- Prove2me | solution 1 for DeGiorgi.norm_fderiv_eq_smoothGradNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:42:01.049739+00:00
-- url     : https://prove2.me/submissions/8ecfc22e-8ae1-408b-a719-3664e7eb9ea0

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x : E} :
    ‖fderiv ℝ u x‖ = smoothGradNorm u x := by
  let v : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)
  have hv :
      v = WithLp.toLp 2
        (fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1)) := by
    have hv_map : (InnerProductSpace.toDual ℝ E) v = fderiv ℝ u x := by
      simp [v]
    ext i
    calc
      v i = inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
        simpa using
          (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) v).symm
      _ = ((InnerProductSpace.toDual ℝ E) v) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [hv_map]
      _ = (WithLp.toLp 2
            (fun j => (fderiv ℝ u x) (EuclideanSpace.single j 1))) i := by
        simp
  calc
    ‖fderiv ℝ u x‖ = ‖v‖ := by
      change ‖fderiv ℝ u x‖ = ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)‖
      exact (((InnerProductSpace.toDual ℝ E).symm.norm_map
        (fderiv ℝ u x))).symm
    _ = smoothGradNorm u x := by
      simp [smoothGradNorm, hv]
end DeGiorgi
