-- Prove2me | solution 1 for GlobalTheory.LKTorus.KerOne.fixOfK_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:17.763452+00:00
-- url     : https://prove2.me/submissions/85176121-9ac0-4aec-bfc4-43e3c789eb1f

import Mathlib
import Definitions.hex_de.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemShaKernelIffLocallyTrivial
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromKSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.KerOne
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
namespace GlobalTheory.LKTorus.KerOne
theorem _root_.solution (c : L →ₐ[ℚ] L) (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) (a : Kˣ) :
    (((fixOfK c hcK a : fixU ℚ c) : Lˣ) : L) = algebraMap K L a := rfl
end GlobalTheory.LKTorus.KerOne
