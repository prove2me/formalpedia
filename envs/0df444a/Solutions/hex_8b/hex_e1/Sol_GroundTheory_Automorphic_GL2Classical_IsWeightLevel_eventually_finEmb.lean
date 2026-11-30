-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.IsWeightLevel.eventually_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:35:20.378123+00:00
-- url     : https://prove2.me/submissions/73329c85-716b-46ca-b938-e7eac3a5901f

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Theorems.hex_1c.hex_b6.Thm_GroundTheory_Automorphic_GL2Classical_isOpen_Gamma0Level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
namespace IsWeightLevel
theorem _root_.solution {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ)
    (g : AdelicGL ℚ 2) : ∀ᶠ y in 𝓝 (1 : FiniteAdelicGL ℚ 2), φ (g * finEmb ℚ 2 y) = φ g :=
  Filter.mem_of_superset ((isOpen_Gamma0Level N).mem_nhds (one_mem _)) fun y hy =>
    hφ.right_level g y hy
end IsWeightLevel
end GroundTheory.Automorphic.GL2Classical
