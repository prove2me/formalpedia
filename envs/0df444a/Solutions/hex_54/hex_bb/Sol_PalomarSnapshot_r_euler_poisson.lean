-- Prove2me | solution 1 for PalomarSnapshot.r_euler_poisson
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:23:20.285006+00:00
-- url     : https://prove2.me/submissions/b4432ae4-82a7-4acf-8b47-c0909e86f3f7

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_8a.hex_dc.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonRSlit


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution (t : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : ∀ i, z i ∈ slitPlane) (i j : ι) :
    (z i - z j) * coordDeriv i (coordDeriv j (regR t b)) z +
      b i * coordDeriv j (regR t b) z - b j * coordDeriv i (regR t b) z = 0 := by
  exact DirichletTransform.carlsonEulerPoissonOperator_regCarlsonRSlit t b hz i j
end PalomarSnapshot
