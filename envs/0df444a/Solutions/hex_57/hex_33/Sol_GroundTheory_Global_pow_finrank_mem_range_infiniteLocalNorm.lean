-- Prove2me | solution 1 for GroundTheory.Global.pow_finrank_mem_range_infiniteLocalNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:51:00.084171+00:00
-- url     : https://prove2.me/submissions/4d078036-511d-4726-aacb-6e177400ce37

import Mathlib
import Definitions.hex_94.hex_58.Def_GroundTheory_GlobalFields_SecondInequality_Statement
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Definitions.hex_9e.hex_dc.Def_GroundTheory_GlobalFields_SecondInequality_PowFinrankMemRangeInfiniteLocalNorm
import Theorems.hex_65.hex_40.Thm_GroundTheory_Global_IdeleNorm_coe_infiniteLocalNorm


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
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Module IntermediateField
open GroundTheory.ProfCoh IdeleGroup IdeleNorm SemiLocal
open scoped TensorProduct NumberField.LiesOver
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution (v : InfinitePlace K) (y : (v.Completion)ˣ) :
    y ^ finrank K L ∈ (infiniteLocalNorm L v).range := by
  classical
  refine ⟨fun w ↦ Units.map (algebraMap v.Completion (w : InfinitePlace L).Completion :
    v.Completion →* (w : InfinitePlace L).Completion) y, ?_⟩
  apply Units.ext
  rw [coe_infiniteLocalNorm, Units.val_pow_eq_pow_val,
    ← GroundTheory.Global.InfinitePlace.sum_finrank_completion (L := L) v, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Units.coe_map]
  exact Algebra.norm_algebraMap (S := (w : InfinitePlace L).Completion) (y : v.Completion)
end GroundTheory.Global
