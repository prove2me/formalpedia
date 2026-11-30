-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.det_epsilon_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:56:43.38714+00:00
-- url     : https://prove2.me/submissions/d96074d9-eddb-4bf1-9871-d3023dc48ff5

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
import Theorems.hex_d8.hex_12.Thm_GroundTheory_Automorphic_GL2Classical_det_toReal
import Theorems.hex_a1.hex_2f.Thm_GroundTheory_Automorphic_GL2Classical_det_toReal_epsilon


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : (epsilon.det.val : ℚ) = -1 := by
  have := det_toReal_epsilon
  rw [det_toReal] at this
  exact_mod_cast this
end GroundTheory.Automorphic.GL2Classical
