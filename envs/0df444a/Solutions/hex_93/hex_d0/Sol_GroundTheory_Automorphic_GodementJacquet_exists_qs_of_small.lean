-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_qs_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:18:04.507519+00:00
-- url     : https://prove2.me/submissions/081b48af-8dc3-4c31-a316-50d0e10c0f9e

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Theorems.hex_4e.hex_4c.Thm_GroundTheory_Automorphic_GodementJacquet_exists_qs_eq
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (S : ℝ) : ∃ ε > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ < ε →
    ∃ s : ℂ, S < s.re ∧ qs F s = x := by
  have hq : (1 : ℝ) < LocalField.residueCard F := by
    exact_mod_cast LocalField.one_lt_residueCard (K := F)
  refine ⟨(LocalField.residueCard F : ℝ) ^ (-S), Real.rpow_pos_of_pos (by linarith) _,
    fun x hx hxε => ?_⟩
  obtain ⟨s, hs, hre⟩ := exists_qs_eq (F := F) hx
  refine ⟨s, ?_, hs⟩
  rw [hre]
  have h1 : Real.logb (LocalField.residueCard F) ‖x‖ <
      Real.logb (LocalField.residueCard F) ((LocalField.residueCard F : ℝ) ^ (-S)) :=
    Real.logb_lt_logb hq (norm_pos_iff.2 hx) hxε
  rw [Real.logb_rpow (by linarith) hq.ne'] at h1
  linarith
end GroundTheory.Automorphic.GodementJacquet
