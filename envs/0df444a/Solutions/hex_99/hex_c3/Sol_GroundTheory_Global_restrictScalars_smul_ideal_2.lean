-- Prove2me | solution 2 for GroundTheory.Global.restrictScalars_smul_ideal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:27.930349+00:00
-- url     : https://prove2.me/submissions/2762ee57-dfa3-4068-b110-34cda75cb228

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped Pointwise
open GroundTheory GroundTheory.Global
variable {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
  [IsGalois K F] [IsGalois K L]
omit [NumberField K] [NumberField F] [NumberField L] [IsGalois K F] [IsGalois K L]
theorem solution (g : Gal(L/F)) (I : Ideal (𝓞 L)) :
    g.restrictScalars K • I = g • I := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
