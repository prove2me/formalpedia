-- Prove2me | solution 1 for GlobalTheory.IwFn.phiS_toFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T02:45:23.397055+00:00
-- url     : https://prove2.me/submissions/7d000ec0-33c3-4c46-8190-697cd276f780

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolCuspLevDeltaNeBot
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IwahoriAdmissibleSet
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.TfJl ValuativeRel Matrix
open GlobalTheory GlobalTheory.IwFn
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a : ℕ}
namespace GlobalTheory.IwFn
theorem _root_.solution (ϖ : kˣ) (S : Finset (Fin a)) : (phiS k ϖ S).toFun = dcFn (iwahori k (Fin a)) (wS k ϖ S) := rfl
end GlobalTheory.IwFn
