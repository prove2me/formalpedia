-- Prove2me | solution 2 for GroundTheory.Global.Artin.fixedFieldMulEquiv_smul_ringOfIntegers
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:11.671485+00:00
-- url     : https://prove2.me/submissions/5d9bece5-d9cd-467f-bcde-104e45a766b4

import Mathlib
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_44.hex_0c.Def_GroundTheory_GlobalFields_Artin_PlacesInfinite
import Definitions.hex_f6.hex_5a.Def_GroundTheory_GlobalFields_Artin_PlacesGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
omit [IsGalois K L]
theorem solution (h : H) (y : 𝓞 L) :
    fixedFieldMulEquiv H h • y = h • y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
