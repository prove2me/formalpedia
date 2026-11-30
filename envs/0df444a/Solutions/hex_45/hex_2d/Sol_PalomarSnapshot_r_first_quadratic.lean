-- Prove2me | solution 1 for PalomarSnapshot.r_first_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:24:29.213978+00:00
-- url     : https://prove2.me/submissions/add31d80-537c-47f5-8433-632a3de27192

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_30.hex_ad.Thm_DirichletTransform_TwoVariable_regRSlit_firstQuadratic


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution (t β x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    regR (2 * t) ![β, β] ![x, y] =
      ((2 : ℂ) ^ (1 - 2 * β) * (Real.sqrt Real.pi : ℂ) * (Gamma β)⁻¹) *
        regR t ![β + t, 1 / 2 - t] ![((x + y) / 2) ^ 2, x * y] := by
  exact DirichletTransform.TwoVariable.regRSlit_firstQuadratic t β x y hx hy
end PalomarSnapshot
