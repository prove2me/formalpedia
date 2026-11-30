-- Prove2me | solution 1 for SYK.CLT.centeredGaussianSquare_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:11.480039+00:00
-- url     : https://prove2.me/submissions/338a3f15-b6f9-4747-b56e-f7e4ee3546e2

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution :
    Measurable centeredGaussianSquare := by
  unfold centeredGaussianSquare
  fun_prop
end SYK.CLT
