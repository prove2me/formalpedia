-- Prove2me | solution 1 for UpperTheory.V.TR.CuspSub.isSmooth_locRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:53:52.744152+00:00
-- url     : https://prove2.me/submissions/9891fa1f-10c6-4847-ab2a-db85867c519b

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Theorems.hex_10.hex_6d.Thm_UpperTheory_V_TR_CuspSub_isSmooth_finPart
import Theorems.hex_41.hex_4f.Thm_GlobalTheory_CuspRep_CuspSub_isSmooth_finPart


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
open UpperTheory.V.TR.CuspSub
variable (π π' : CuspSub E a)
variable {π π'}
variable (π)
namespace UpperTheory.V.TR.CuspSub
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) : GlobalTheory.PRep.IsSmooth (π.locRep w) := fun φ =>
  (π.isSmooth_finPart φ).preimage (GlobalTheory.CuspRep.CuspSub.continuous_locGL w)
end UpperTheory.V.TR.CuspSub
