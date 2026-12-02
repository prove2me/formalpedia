-- Prove2me | solution 1 for GroundTheory.Global.ker_infiniteLocalSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:46.537828+00:00
-- url     : https://prove2.me/submissions/766f469d-ca15-41d5-b5fc-a96f72f6b8dd

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Theorems.hex_0a.hex_33.Thm_GroundTheory_Global_conjAt_of_isReal
import Theorems.hex_fd.hex_3f.Thm_GroundTheory_Global_conjAt_ne_one
import Theorems.hex_fa.hex_ea.Thm_GroundTheory_Global_infiniteLocalSymbol_apply
import Theorems.hex_1e.hex_31.Thm_GroundTheory_Global_infiniteLocalSymbol_of_not_isReal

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
theorem _root_.solution (w : v.placesOver L) :
    (infiniteLocalSymbol L v).ker = InfinitePlace.normSubgroup v (w : InfinitePlace L) := by
  by_cases h2 : v.IsReal ∧ (w : InfinitePlace L).IsComplex
  · obtain ⟨hv, hw⟩ := h2
    have hram : (w : InfinitePlace L).IsRamified K :=
      isRamified_iff.2 ⟨hw, by rw [InfinitePlace.LiesOver.comap_eq (w : InfinitePlace L) v]; exact hv⟩
    ext x
    rw [MonoidHom.mem_ker, infiniteLocalSymbol_apply L v hv w,
      InfinitePlace.mem_normSubgroup_iff hv hw]
    have hx0 : extensionEmbeddingOfIsReal hv x ≠ 0 := (map_ne_zero _).2 x.ne_zero
    constructor
    · intro h
      by_contra hneg
      rw [if_pos (lt_of_le_of_ne (not_lt.1 hneg) hx0)] at h
      exact conjAt_ne_one hram h
    · intro h
      rw [if_neg (not_lt.2 h.le)]
  · rw [InfinitePlace.normSubgroup_eq_top (w : InfinitePlace L) h2, eq_top_iff]
    intro x _
    rw [MonoidHom.mem_ker]
    by_cases hv : v.IsReal
    · have hw : (w : InfinitePlace L).IsReal := not_isComplex_iff_isReal.1 fun hw ↦ h2 ⟨hv, hw⟩
      rw [infiniteLocalSymbol_apply L v hv w, conjAt_of_isReal hw, ite_self]
    · rw [infiniteLocalSymbol_of_not_isReal L v hv, MonoidHom.one_apply]
end GroundTheory.Global
