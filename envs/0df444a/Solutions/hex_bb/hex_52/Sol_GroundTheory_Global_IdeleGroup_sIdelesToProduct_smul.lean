-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.sIdelesToProduct_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:19.200281+00:00
-- url     : https://prove2.me/submissions/b209bef7-4de6-417c-a310-da49c869071d

import Mathlib
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
import Definitions.hex_c7.hex_6b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_IntegerUnits
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_7f.hex_9e.Thm_GroundTheory_Global_IdeleGroup_finiteProjAbove_smul
import Theorems.hex_3e.hex_86.Thm_GroundTheory_Global_IdeleGroup_infiniteProjAbove_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (S : Set (HeightOneSpectrum (𝓞 K)))
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : L ≃ₐ[K] L) (x : sIdeles (placesAbove L S)) :
    sIdelesToProduct S (σ • x) = σ • sIdelesToProduct S x := by
  refine Prod.ext (funext fun v ↦ ?_) (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_))
  · exact infiniteProjAbove_smul v σ (x : IdeleGroup L)
  · exact finiteProjAbove_smul v.1 σ (x : IdeleGroup L)
  · apply integerUnitsAboveIncl_injective v.1
    change integerUnitsAboveIncl v.1 (sIdelesIntegerPart S (σ • x) v) =
      integerUnitsAboveIncl v.1 (σ • sIdelesIntegerPart S x v)
    rw [integerUnitsAboveIncl_smul, integerUnitsAboveIncl_sIdelesIntegerPart,
      integerUnitsAboveIncl_sIdelesIntegerPart, coe_smul_sIdeles]
    exact finiteProjAbove_smul v.1 σ (x : IdeleGroup L)
end GroundTheory.Global.IdeleGroup
