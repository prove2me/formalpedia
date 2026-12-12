-- Prove2me | solution 1 for GlobalTheory.EisModular.clsEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:19.012486+00:00
-- url     : https://prove2.me/submissions/e5f1906a-d402-4d58-a6e5-3b543e408f7e

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualIffLatM
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open NumberField Complex GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.RealMult GlobalTheory.LatJet
open GlobalTheory GlobalTheory.EisModular
variable {F : Type} [Field F] [NumberField F]
variable {𝔞 𝔟 : Frac F} {a b c d : F}
namespace GlobalTheory.EisModular
theorem _root_.solution (h : InModularGroup 𝔞 𝔟 a b c d) (p : LatPair 𝔞 𝔟) :
    clsEquiv h (Quotient.mk _ p) = Quotient.mk _ (latEquiv h p) := rfl
end GlobalTheory.EisModular
