-- Prove2me | solution 1 for UpperTheory.V.Af.isOpen_Ohat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:40.624547+00:00
-- url     : https://prove2.me/submissions/8c80ccc7-98cc-410e-b563-1cf0328d4c32

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Theorems.hex_32.hex_c2.Thm_UpperTheory_V_Af_mem_Ohat
import Theorems.hex_98.hex_b7.Thm_GroundTheory_Global_isOpen_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}
namespace UpperTheory.V.Af
theorem _root_.solution : IsOpen (Ohat F : Set (Af F)) := by
  convert GroundTheory.Global.isOpen_integralFiniteAdeles (R := 𝓞 F) (K := F) using 1
  exact Set.ext fun _ => mem_Ohat
end UpperTheory.V.Af
