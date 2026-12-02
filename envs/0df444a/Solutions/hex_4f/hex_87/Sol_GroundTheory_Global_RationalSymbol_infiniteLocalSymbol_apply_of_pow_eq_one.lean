-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.infiniteLocalSymbol_apply_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:35:47.107789+00:00
-- url     : https://prove2.me/submissions/6b47e942-a647-4a71-b91d-7304387a58e3

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Theorems.hex_da.hex_0b.Thm_GroundTheory_Global_RationalSymbol_conjAt_apply_of_pow_eq_one
import Theorems.hex_d8.hex_e5.Thm_GroundTheory_Global_IdeleNorm_nonempty_infinitePlacesOver
import Theorems.hex_fa.hex_ea.Thm_GroundTheory_Global_infiniteLocalSymbol_apply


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
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
variable (L) [IsMulCommutative (L ≃ₐ[ℚ] L)]
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (w : InfinitePlace ℚ) (x : w.Completionˣ) {ζ : L}
    {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) :
    infiniteLocalSymbol L w x ζ =
      if InfinitePlace.Completion.extensionEmbeddingOfIsReal
        (RationalIdeles.isReal_infinitePlace w) x < 0 then ζ⁻¹ else ζ := by
  obtain ⟨w'⟩ := IdeleNorm.nonempty_infinitePlacesOver L w
  rw [infiniteLocalSymbol_apply L w (RationalIdeles.isReal_infinitePlace w) w' x]
  split_ifs
  · exact conjAt_apply_of_pow_eq_one _ hn hζ
  · rfl
end GroundTheory.Global.RationalSymbol
