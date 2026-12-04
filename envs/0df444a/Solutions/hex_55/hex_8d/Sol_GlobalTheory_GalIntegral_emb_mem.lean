-- Prove2me | solution 1 for GlobalTheory.GalIntegral.emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:29:24.564485+00:00
-- url     : https://prove2.me/submissions/e4fef82d-341d-48d0-b9f1-e9714b049f11

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_12.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIntegralGaloisRep
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual
open GlobalTheory GlobalTheory.GalIntegral
variable {l : ℕ} [Fact l.Prime] (LL : FinExt l)
namespace GlobalTheory.GalIntegral
theorem _root_.solution (x : ↥(OL LL)) : emb LL x ∈ LL.1 := (x : ↥LL.1).2
end GlobalTheory.GalIntegral
