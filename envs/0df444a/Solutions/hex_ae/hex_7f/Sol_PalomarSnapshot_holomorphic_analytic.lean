-- Prove2me | solution 1 for PalomarSnapshot.holomorphic_analytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:14:01.267337+00:00
-- url     : https://prove2.me/submissions/6566b3b1-fcb3-42b2-9697-39ea0be7645d

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_24.hex_90.Thm_DifferentiableOn_analyticOnNhd_finiteDimensional
import Theorems.hex_8a.hex_c3.Thm_Differentiable_analyticOnNhd_finiteDimensional
import Theorems.hex_3a.hex_76.Thm_TendstoLocallyUniformlyOn_analyticOnNhd_finiteDimensional


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} {f : E → F} (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) :
    AnalyticOnNhd ℂ f U := by
  exact hf.analyticOnNhd_finiteDimensional hU
end PalomarSnapshot
