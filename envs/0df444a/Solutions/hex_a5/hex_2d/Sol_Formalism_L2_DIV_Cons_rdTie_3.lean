-- Prove2me | solution 3 for Formalism.L2.DIV.Cons.rdTie
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:34:09.555158+00:00
-- url     : https://prove2.me/submissions/2601eca4-c00f-486a-93cc-9ffc977420e5

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_43.hex_96.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBNum
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
theorem solution (L : SizeData₂ D) (Del h0 : ℕ) : (ofRecord D L Del h0).rd = D.host.rdE := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofRecord; try unfold Del; try unfold D.host.rdE; first | rfl | omega | ring | norm_num | simp_all | grind)
