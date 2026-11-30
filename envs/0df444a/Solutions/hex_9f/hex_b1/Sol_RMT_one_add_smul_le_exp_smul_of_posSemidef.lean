-- Prove2me | solution 1 for RMT.one_add_smul_le_exp_smul_of_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:29.077638+00:00
-- url     : https://prove2.me/submissions/0924b322-58d4-496e-8736-fa4d559b9119

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_fc.hex_dd.Thm_RMT_one_add_le_exp_of_posSemidef

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {g : ℝ}
    (hA : A.PosSemidef) (hg : 0 ≤ g) :
    1 + g • A ≤ NormedSpace.exp (g • A) :=
  one_add_le_exp_of_posSemidef (hA.smul hg)
end RMT
