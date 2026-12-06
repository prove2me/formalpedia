-- Prove2me | solution 1 for GroundTheory.Automorphic.mem_range_infiniteLocalNorm_of_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:27.96775+00:00
-- url     : https://prove2.me/submissions/d3b15a3b-8801-4a3f-9608-e8af7427374c

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Theorems.hex_5e.hex_54.Thm_GroundTheory_Global_Algebra_norm_pi
import Theorems.hex_65.hex_40.Thm_GroundTheory_Global_IdeleNorm_coe_infiniteLocalNorm
import Theorems.hex_06.hex_ad.Thm_GroundTheory_Global_SemiLocal_norm_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory.Global.SemiLocal
open scoped NumberField.LiesOver
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
open scoped Classical
namespace GroundTheory.Automorphic
theorem _root_.solution (v : InfinitePlace K) (x : (v.Completion)ˣ)
    (z : v.Completion ⊗[K] L) (hz : (x : v.Completion) = Algebra.norm v.Completion z) :
    x ∈ (IdeleNorm.infiniteLocalNorm L v).range := by
  set p := GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := L) v z
  have hp : (x : v.Completion) = ∏ w, Algebra.norm v.Completion (p w) := by
    rw [hz, ← GroundTheory.Global.Algebra.norm_pi, Algebra.norm_eq_of_algEquiv]
  have hp0 : ∀ w, p w ≠ 0 := by
    intro w h0
    apply x.ne_zero
    rw [hp]
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h0, Algebra.norm_zero])
  refine ⟨fun w ↦ Units.mk0 (p w) (hp0 w), Units.ext ?_⟩
  rw [IdeleNorm.coe_infiniteLocalNorm, hp]
  rfl
end GroundTheory.Automorphic
