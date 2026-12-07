-- Prove2me | solution 2 for GlobalTheory.IntDescend.incl_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:27:40.713581+00:00
-- url     : https://prove2.me/submissions/8285d801-9508-4bb3-9d97-2431d27f6918

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftIntSpec
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory GlobalTheory.IntDescend
variable {l : ℕ} [Fact l.Prime] (LL : FinExt l)
theorem solution : Function.Injective ((LL.1.val.toRingHom).comp ((OL LL).val.toRingHom)) := by 
  first | rfl | exact Eq.symm (by rfl) | (ext; simp) | simp | simp_all | ring | tauto
