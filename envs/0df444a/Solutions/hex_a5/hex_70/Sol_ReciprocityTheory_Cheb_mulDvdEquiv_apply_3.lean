-- Prove2me | solution 3 for ReciprocityTheory.Cheb.mulDvdEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:31.617621+00:00
-- url     : https://prove2.me/submissions/59e066b8-a6da-434a-8d4c-3c1cff5a6010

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold mulDvdEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
