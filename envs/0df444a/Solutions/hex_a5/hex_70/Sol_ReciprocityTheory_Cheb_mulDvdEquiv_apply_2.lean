-- Prove2me | solution 2 for ReciprocityTheory.Cheb.mulDvdEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:21.590906+00:00
-- url     : https://prove2.me/submissions/ef9808b8-6e5a-4b42-afe0-94c75b2eaf1b

import Definitions.hex_00.hex_1b.Def_ReciprocityTheory_Chebotarev_Ucoord
import Definitions.hex_b8.hex_e9.Def_ReciprocityTheory_Chebotarev_ChebyshevLambdaSubPsiBounded
import Definitions.hex_10.hex_0b.Def_ReciprocityTheory_Chebotarev_CTrick
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.Units
open scoped Classical
open ReciprocityTheory ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E]
theorem solution (c b : NZIdeal E) : (mulDvdEquiv c b).1.1 = c.1 * b.1 := by 
  rfl
