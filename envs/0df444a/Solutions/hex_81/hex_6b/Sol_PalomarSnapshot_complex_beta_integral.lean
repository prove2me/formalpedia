-- Prove2me | solution 1 for PalomarSnapshot.complex_beta_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:17:24.427525+00:00
-- url     : https://prove2.me/submissions/ddbd36d3-c6fc-4781-a2c9-058645487005

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_e6.hex_36.Thm_Complex_mvBeta_eq_integral


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution {b : ι → ℂ} (hb : ∀ i, 0 < (b i).re) :
    (∏ i, Gamma (b i)) / Gamma (∑ i, b i) =
      ∫ u in simplex, ∏ i, (u i : ℂ) ^ (b i - 1) ∂simplexMeasure := by
  exact Complex.mvBeta_eq_integral hb
end PalomarSnapshot
