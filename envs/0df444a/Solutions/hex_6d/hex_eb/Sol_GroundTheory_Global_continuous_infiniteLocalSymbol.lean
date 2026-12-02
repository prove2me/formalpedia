-- Prove2me | solution 1 for GroundTheory.Global.continuous_infiniteLocalSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:26:00.246756+00:00
-- url     : https://prove2.me/submissions/27785246-07b7-48ef-bf9a-4b5395e19f68

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Theorems.hex_73.hex_8a.Thm_GroundTheory_Global_range_infiniteLocalNorm_le_ker_infiniteLocalSymbol
import Theorems.hex_a8.hex_5f.Thm_GroundTheory_Global_IdeleNorm_isOpen_range_infiniteLocalNorm
import Theorems.hex_8e.hex_8a.Thm_GroundTheory_Global_continuous_monoidHom_of_isOpen_ker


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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : InfinitePlace K)
namespace GroundTheory.Global
theorem _root_.solution : Continuous (infiniteLocalSymbol L v) :=
  continuous_monoidHom_of_isOpen_ker _ (Subgroup.isOpen_mono
    (range_infiniteLocalNorm_le_ker_infiniteLocalSymbol L v)
    (IdeleNorm.isOpen_range_infiniteLocalNorm v))
end GroundTheory.Global
