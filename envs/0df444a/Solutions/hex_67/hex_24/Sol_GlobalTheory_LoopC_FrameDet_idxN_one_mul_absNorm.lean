-- Prove2me | solution 1 for GlobalTheory.LoopC.FrameDet.idxN_one_mul_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:28:12.761976+00:00
-- url     : https://prove2.me/submissions/7e92a639-494a-4a7c-9d1d-743a673aecde

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrameDet
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LoopC.FrameDet
theorem _root_.solution (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hI : 1 ≤ I) :
    (idxN (I : Submodule (𝓞 K) K) (1 : Submodule (𝓞 K) K) : ℚ) * FractionalIdeal.absNorm I = 1 := by
  have h0 : I ≠ 0 := by
    rintro rfl
    exact one_ne_zero (le_antisymm hI (FractionalIdeal.zero_le _))
  let u := Units.mk0 I h0
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Free.ChooseBasisIndex ℤ u :=
    Fintype.equivOfCardEq (by
      rw [← finrank_eq_card_chooseBasisIndex, ← finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank])
  have h1 := det_basisOfFractionalIdeal_eq_absNorm K u e
  have hle : (1 : Submodule (𝓞 K) K) ≤ I := by
    rw [← FractionalIdeal.coe_one (S := nonZeroDivisors (𝓞 K))]
    exact hI
  have h2 := AddSubgroup.relIndex_eq_abs_det _ _ ((Submodule.toAddSubgroup_le _ _).mpr hle) (integralBasis K)
    ((basisOfFractionalIdeal K u).reindex e.symm) (by
      rw [← Submodule.span_int_eq_addSubgroupClosure]
      ext x
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup, mem_span_integralBasis, Submodule.mem_one]
      rfl) (by
      rw [← Submodule.span_int_eq_addSubgroupClosure, Basis.range_reindex]
      ext x
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup, mem_span_basisOfFractionalIdeal]
      rfl)
  have h3 : FractionalIdeal.absNorm I = _ := h1.symm
  rw [idxN, h2, h3, ← abs_mul, mul_comm, Basis.det_mul_det, Basis.det_self, abs_one]
end GlobalTheory.LoopC.FrameDet
