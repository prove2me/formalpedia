-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.starProjection_fixU_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:46:40.770567+00:00
-- url     : https://prove2.me/submissions/9e89e8eb-dc6c-409c-81f6-1b0622a0c557

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Theorems.hex_f7.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archRepT_mem_fixU
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_89.hex_01.Thm_GroundTheory_Automorphic_UnitaryRep_isInvariant_iff_commute_starProjection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (a : archGroup K n) :
    (fixU μ U).starProjection ∘L archRepT μ a = archRepT μ a ∘L (fixU μ U).starProjection := by
  have h := ((UnitaryRep.isInvariant_iff_commute_starProjection (π := archURepT μ) (fixU μ U)).1
    (fun b y hy => archRepT_mem_fixU μ b hy)) a
  exact h.eq.symm
end GroundTheory.Automorphic.CuspidalSpectrum
