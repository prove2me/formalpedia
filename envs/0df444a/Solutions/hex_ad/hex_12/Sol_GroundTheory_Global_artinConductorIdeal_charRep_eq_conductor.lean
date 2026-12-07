-- Prove2me | solution 1 for GroundTheory.Global.artinConductorIdeal_charRep_eq_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:00.962925+00:00
-- url     : https://prove2.me/submissions/a70c1a1c-cc8d-4212-a630-7cf1c1fc0a2d

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_bc.hex_25.Def_GroundTheory_LocalFields_ArtinConductorMax
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Theorems.hex_14.hex_3e.Thm_GroundTheory_Global_artinExponent_charRep
import Theorems.hex_05.hex_20.Thm_GroundTheory_Global_conductorExponentAt_heckeCharacterOfChar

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
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)
namespace GroundTheory.Global
theorem _root_.solution :
    artinConductorIdeal (charRep χ) = (heckeCharacterOfChar χ).conductor :=
  finprod_congr fun v ↦ by
    rw [artinExponent_charRep, ← conductorExponentAt_heckeCharacterOfChar]
end GroundTheory.Global
