-- Prove2me | solution 2 for GroundTheory.Brauer.BrauerGroup.baseChange_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:57.547485+00:00
-- url     : https://prove2.me/submissions/167d8926-caee-48ca-b3b0-31335615b306

import Mathlib
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_be.hex_52.Def_GroundTheory_Brauer_BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct
universe u v
open GroundTheory.Brauer.BrauerGroup
variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]
variable {K L}
theorem solution (A : CSA.{u, u} K) :
    baseChange K L ⟦A⟧ = ⟦baseChangeCSA L A⟧ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold baseChange; try unfold baseChangeCSA; first | rfl | ring | abel | norm_num | simp_all | grind)
