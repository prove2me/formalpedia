-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.coe_finiteEmbedAbove_snd_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:44:15.991954+00:00
-- url     : https://prove2.me/submissions/f64f95ea-d9e0-4de8-a8df-1e028b443e87

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Theorems.hex_e3.hex_68.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleAbove_apply_of_not

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ)
    {w : HeightOneSpectrum (𝓞 L)} (h : ¬ w.asIdeal.LiesOver v.asIdeal) :
    ((finiteEmbedAbove v y : IdeleGroup L) : 𝔸[L]).2 w = 1 :=
  finiteAdeleAbove_apply_of_not v _ h
end GroundTheory.Global.IdeleGroup
