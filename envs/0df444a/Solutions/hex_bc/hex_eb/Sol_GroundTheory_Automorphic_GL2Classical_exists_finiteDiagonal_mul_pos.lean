-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_finiteDiagonal_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:38:50.155648+00:00
-- url     : https://prove2.me/submissions/627e1c5c-aaa0-45c3-90e2-a84e8af72f53

import Mathlib
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_1c.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Periodic
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Theorems.hex_a1.hex_2f.Thm_GroundTheory_Automorphic_GL2Classical_det_toReal_epsilon
import Theorems.hex_e8.hex_7c.Thm_GroundTheory_Automorphic_GL2Classical_exists_eq_finiteDiagonal_mul
import Theorems.hex_ad.hex_9f.Thm_GroundTheory_Automorphic_GL2Classical_finiteDiagonal_epsilon_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (N)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (w : FiniteAdelicGL ℚ 2) (h : GL (Fin 2) ℝ) :
    ∃ γ : GL (Fin 2) ℚ, ∃ u ∈ Gamma0Level N, w = finiteDiagonal ℚ 2 γ * u ∧
      0 < ((toReal γ)⁻¹ * h).det.val := by
  obtain ⟨γ₀, u₀, hu₀, hw⟩ := exists_eq_finiteDiagonal_mul N w
  by_cases hs : 0 < ((toReal γ₀)⁻¹ * h).det.val
  · exact ⟨γ₀, u₀, hu₀, hw, hs⟩
  · refine ⟨γ₀ * epsilon, (finiteDiagonal ℚ 2 epsilon)⁻¹ * u₀,
      mul_mem (inv_mem (finiteDiagonal_epsilon_mem N)) hu₀, ?_, ?_⟩
    · rw [hw, map_mul, mul_assoc, mul_inv_cancel_left]
    · have hneg : ((toReal γ₀)⁻¹ * h).det.val < 0 :=
        lt_of_le_of_ne (not_lt.1 hs) (Units.ne_zero _)
      have e : (toReal (γ₀ * epsilon))⁻¹ * h = (toReal epsilon)⁻¹ * ((toReal γ₀)⁻¹ * h) := by
        rw [map_mul, _root_.mul_inv_rev, mul_assoc]
      rw [e, map_mul, Units.val_mul, map_inv, Units.val_inv_eq_inv_val, det_toReal_epsilon, inv_neg,
        inv_one]
      linarith
end GroundTheory.Automorphic.GL2Classical
