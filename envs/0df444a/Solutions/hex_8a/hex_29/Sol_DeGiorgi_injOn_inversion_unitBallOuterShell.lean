-- Prove2me | solution 1 for DeGiorgi.injOn_inversion_unitBallOuterShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:09:17.280191+00:00
-- url     : https://prove2.me/submissions/416636f9-5671-4cc1-a013-2effb978de00

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution :
    InjOn (EuclideanGeometry.inversion (0 : E) 1) (unitBallOuterShell (d := d)) := by
  exact (EuclideanGeometry.inversion_injective (c := (0 : E)) (R := (1 : ℝ)) one_ne_zero).injOn
end DeGiorgi
