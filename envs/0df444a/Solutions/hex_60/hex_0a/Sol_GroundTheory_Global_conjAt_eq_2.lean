-- Prove2me | solution 2 for GroundTheory.Global.conjAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:41:56.288719+00:00
-- url     : https://prove2.me/submissions/2677252e-e754-43b8-a2b7-aa09dfeb167d

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Theorems.hex_2e.hex_86.Thm_GroundTheory_Global_conjAt_smul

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
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] {v : InfinitePlace K}
    (w w' : v.placesOver L) : conjAt K (w : InfinitePlace L) = conjAt K (w' : InfinitePlace L) := by
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) w w'
  rw [InfinitePlace.coe_smul_placesOver, conjAt_smul]
end GroundTheory.Global
