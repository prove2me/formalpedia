-- Prove2me | solution 1 for UpperTheory.V.TR.dchi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:35:33.504823+00:00
-- url     : https://prove2.me/submissions/b531676a-f8e5-4c9d-8658-c222a5557a89

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Theorems.hex_48.hex_76.Thm_UpperTheory_V_TR_chiInf_expU
import Theorems.hex_38.hex_13.Thm_UpperTheory_V_TR_dchi_eq_of_exp
import Theorems.hex_49.hex_b8.Thm_GlobalTheory_CuspRep_chiInf_expU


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
theorem _root_.solution (χ χ' : HChar E) (z : Rinf E) : dchi (χ * χ') z = dchi χ z + dchi χ' z :=
  dchi_eq_of_exp (χ * χ') ((dchi χ).toLinearMap + (dchi χ').toLinearMap) (fun z => by
    change ((chiInf χ (expU z) * chiInf χ' (expU z) : ℂˣ) : ℂ) = Complex.exp (dchi χ z + dchi χ' z)
    rw [Units.val_mul, chiInf_expU, chiInf_expU, Complex.exp_add]) z
end UpperTheory.V.TR
