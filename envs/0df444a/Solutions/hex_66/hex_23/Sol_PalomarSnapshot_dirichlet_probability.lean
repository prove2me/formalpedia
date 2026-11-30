-- Prove2me | solution 1 for PalomarSnapshot.dirichlet_probability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:19:19.341989+00:00
-- url     : https://prove2.me/submissions/2ac0531c-f0aa-46d8-b887-cbaec8becc45

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_isProbabilityMeasure_dirichletMeasure


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution [Nonempty ι] {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    IsProbabilityMeasure (realDirichlet b) := by
  exact ProbabilityTheory.isProbabilityMeasure_dirichletMeasure hb
end PalomarSnapshot
