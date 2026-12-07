-- Prove2me | solution 2 for NagataFactoriality.Localization.mk_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:50.393248+00:00
-- url     : https://prove2.me/submissions/352c81fe-ae50-420b-9a3f-3db6c6c3a100

import Mathlib.RingTheory.Localization.Basic
import Definitions.hex_9d.hex_fd.Def_NagataFactoriality_Localization_MultSet
import Definitions.hex_f2.hex_6b.Def_NagataFactoriality_Localization_Localization
set_option autoImplicit false
open NagataFactoriality
open NagataFactoriality.Localization
variable {α : Type*} [CommRing α] {S : Submonoid α}
theorem solution (a : α) : mk (S := S) a 1 S.one_mem = of (S := S) a := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
