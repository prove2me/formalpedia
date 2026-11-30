-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_bound_liftEquiv_cuspForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:19.635959+00:00
-- url     : https://prove2.me/submissions/0fd9fb9c-1a65-48d3-bf1a-18ceb08a5e53

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Theorems.hex_3c.hex_f3.Thm_GroundTheory_Automorphic_GL2Classical_norm_adelicLift
import Theorems.hex_00.hex_3a.Thm_GroundTheory_Automorphic_GL2Classical_sqrt_zpow_eq_rpow
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply



set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    ∃ C, ∀ g, ‖(liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) g‖ ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f
  refine ⟨C, fun g => ?_⟩
  rw [liftEquiv_apply]
  obtain ⟨z, hz⟩ := norm_adelicLift (N := N) (k := k) (f.toSlashInvariantForm : ℍ → ℂ) g
  rw [hz]
  have hy := z.im_pos
  have hpow : 0 < z.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hy _
  have h1 : ‖(f.toSlashInvariantForm : ℍ → ℂ) z‖ ≤ C / z.im ^ ((k : ℝ) / 2) := hC z
  rw [sqrt_zpow_eq_rpow hy]
  calc z.im ^ ((k : ℝ) / 2) * ‖(f.toSlashInvariantForm : ℍ → ℂ) z‖
      ≤ z.im ^ ((k : ℝ) / 2) * (C / z.im ^ ((k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h1 hpow.le
    _ = C := by field_simp
end GroundTheory.Automorphic.GL2Classical
