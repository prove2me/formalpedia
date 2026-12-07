-- Prove2me | solution 2 for NagataFactoriality.Localization.of_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:01.833314+00:00
-- url     : https://prove2.me/submissions/917a5f2d-e935-4187-8f51-d2cce9f28ec2

import Mathlib.RingTheory.Localization.Basic
import Definitions.hex_9d.hex_fd.Def_NagataFactoriality_Localization_MultSet
import Definitions.hex_f2.hex_6b.Def_NagataFactoriality_Localization_Localization
set_option autoImplicit false
open NagataFactoriality
open NagataFactoriality.Localization
variable {α : Type*} [CommRing α] {S : Submonoid α}
theorem solution (a : α) : of (S := S) (-a) = -of (S := S) a := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
