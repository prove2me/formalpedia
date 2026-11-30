-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.measurableSet_levelIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:35:24.189329+00:00
-- url     : https://prove2.me/submissions/cc246a59-3b9c-4b83-a8b7-33c01aa84954

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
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
theorem _root_.solution : MeasurableSet (levelIdeal N) :=
  (isOpen_levelIdeal N).measurableSet
end GroundTheory.Automorphic.GL2Classical
