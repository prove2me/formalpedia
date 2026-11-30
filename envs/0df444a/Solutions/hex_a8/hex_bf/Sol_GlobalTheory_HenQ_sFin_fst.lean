-- Prove2me | solution 1 for GlobalTheory.HenQ.sFin_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:10:24.034492+00:00
-- url     : https://prove2.me/submissions/2ecb347e-7c7a-4d82-b2ba-ea60a68069fa

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_47.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFinGLLeInvAbsDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HenQ
open GlobalTheory.CuspRep (GA Af finGL)
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.HenQ
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.HenQ
theorem _root_.solution (x : Af K) : (GlobalTheory.CuspRep.sFin K x).1 = 0 := rfl
end GlobalTheory.HenQ
