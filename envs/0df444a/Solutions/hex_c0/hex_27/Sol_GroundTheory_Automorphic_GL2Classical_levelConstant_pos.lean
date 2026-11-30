-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.levelConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:43:38.210974+00:00
-- url     : https://prove2.me/submissions/7d181652-ed32-48a9-98e5-f92b1f3fa98a

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Theorems.hex_ff.hex_60.Thm_GroundTheory_Automorphic_GL2Classical_levelIdeal_subset
import Theorems.hex_85.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_addHaarScalarFactor_pos
import Theorems.hex_ce.hex_1f.Thm_GroundTheory_Automorphic_GL2Classical_isOpen_levelIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : 0 < levelConstant N := by
  refine mul_pos (ENNReal.toReal_pos ?_ ?_) (by exact_mod_cast addHaarScalarFactor_pos)
  · exact ((isOpen_levelIdeal N).measure_pos _ ⟨0, zero_mem_levelIdeal N⟩).ne'
  · exact (measure_mono (levelIdeal_subset N)).trans_lt
      (isCompact_integralFiniteAdeles ℚ).measure_lt_top |>.ne
end GroundTheory.Automorphic.GL2Classical
