-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.coe_infiniteEmbedAbove_fst_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:09:22.405137+00:00
-- url     : https://prove2.me/submissions/c5a6b4c4-1e3a-46e5-bd5b-7ee072c195cb

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces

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
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)
omit [NumberField K]
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (y : (w : v.placesOver L) → (w.1.Completion)ˣ)
    {w : InfinitePlace L} (h : w ∉ v.placesOver L) :
    ((infiniteEmbedAbove v y : IdeleGroup L) : 𝔸[L]).1 w = 1 :=
  infiniteAdeleAboveFun_apply_of_not v _ h
end GroundTheory.Global.IdeleGroup
