-- Prove2me | solution 1 for GlobalTheory.LocalData.resChar_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:28:49.721081+00:00
-- url     : https://prove2.me/submissions/23d836b5-0e11-42f9-98d7-46f29c470a16

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.LocalData
theorem _root_.solution : (resChar p).Prime := by
  haveI := p.isMaximal
  letI := Ideal.Quotient.field p.asIdeal
  haveI : Finite (𝓞 F ⧸ p.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ p.ne_bot
  exact CharP.char_is_prime (𝓞 F ⧸ p.asIdeal) _
end GlobalTheory.LocalData
