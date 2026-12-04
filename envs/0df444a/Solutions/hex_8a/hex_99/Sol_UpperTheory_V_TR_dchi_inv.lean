-- Prove2me | solution 1 for UpperTheory.V.TR.dchi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:49.171534+00:00
-- url     : https://prove2.me/submissions/67e1c7ba-cb31-4685-ae41-78396dbc7310

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Theorems.hex_4c.hex_f6.Thm_UpperTheory_V_TR_dchi_mul
import Theorems.hex_ed.hex_ce.Thm_UpperTheory_V_TR_dchi_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
namespace UpperTheory.V.TR
theorem _root_.solution (χ : HChar E) (z : Rinf E) : dchi χ⁻¹ z = -dchi χ z :=
  eq_neg_of_add_eq_zero_left (by rw [← dchi_mul, inv_mul_cancel, dchi_one])
end UpperTheory.V.TR
