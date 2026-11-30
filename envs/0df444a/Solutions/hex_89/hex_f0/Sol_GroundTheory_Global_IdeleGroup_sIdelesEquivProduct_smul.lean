-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.sIdelesEquivProduct_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:36.176981+00:00
-- url     : https://prove2.me/submissions/627dbacf-25ce-4041-9be3-81c4082d6f12

import Mathlib
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
import Definitions.hex_c7.hex_6b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_IntegerUnits
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Theorems.hex_bb.hex_52.Thm_GroundTheory_Global_IdeleGroup_sIdelesToProduct_smul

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
variable (S : Set (HeightOneSpectrum (𝓞 K)))
variable {S}
variable (S)
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (hS : S.Finite) (σ : L ≃ₐ[K] L) (x : sIdeles (placesAbove L S)) :
    sIdelesEquivProduct S hS (σ • x) = σ • sIdelesEquivProduct S hS x :=
  sIdelesToProduct_smul S σ x
end GroundTheory.Global.IdeleGroup
