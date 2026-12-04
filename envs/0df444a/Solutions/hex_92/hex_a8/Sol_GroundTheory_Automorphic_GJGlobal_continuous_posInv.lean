-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.continuous_posInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:42:37.049849+00:00
-- url     : https://prove2.me/submissions/a3054ef1-1508-4578-b2d9-4674ecb3ec0c

import Mathlib
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire
import Definitions.hex_0a.hex_05.Def_GroundTheory_AutomorphicForms_GL2_GJGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate Asymptotics
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution : Continuous fun s : {r : ℝ // 0 < r} => s⁻¹ := by
  have h : Continuous fun s : {r : ℝ // 0 < r} => ((s : ℝ))⁻¹ :=
    continuous_subtype_val.inv₀ fun s => s.2.ne'
  exact h.subtype_mk _
end GroundTheory.Automorphic.GJGlobal
