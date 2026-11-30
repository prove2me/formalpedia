-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.finiteDiagonal_mem_Gamma0Level_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:03:47.520208+00:00
-- url     : https://prove2.me/submissions/ed9553dc-1a6a-47f6-9abb-1744ea2d8518

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Theorems.hex_9e.hex_1f.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Automorphic_GL2Classical_intCast_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {γ : GL (Fin 2) ℚ} (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : ∀ i j, (A i j : ℚ) = γ i j) (hB : ∀ i j, (B i j : ℚ) = (γ⁻¹ : GL (Fin 2) ℚ) i j)
    (hN : (N : ℤ) ∣ A 1 0) : finiteDiagonal ℚ 2 γ ∈ Gamma0Level N := by
  refine ⟨(mem_integralFiniteGL_iff ℚ 2).2 ⟨fun i j => ?_, fun i j => ?_⟩, ?_⟩
  · rw [finiteDiagonal_apply, ← hA, map_intCast]
    exact intCast_mem_integralFiniteAdeles _
  · rw [← map_inv, finiteDiagonal_apply, ← hB, map_intCast]
    exact intCast_mem_integralFiniteAdeles _
  · obtain ⟨m, hm⟩ := hN
    refine ⟨(m : 𝔸f), intCast_mem_integralFiniteAdeles m, ?_⟩
    change algebraMap ℚ 𝔸f (γ 1 0) = _
    rw [← hA, hm, Int.cast_mul, map_mul, map_intCast, map_intCast, Int.cast_natCast]
end GroundTheory.Automorphic.GL2Classical
