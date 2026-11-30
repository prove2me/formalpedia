-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_le_ordDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:42:27.268646+00:00
-- url     : https://prove2.me/submissions/f538ac2d-2577-4a94-a591-2f8529a47979

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Theorems.hex_58.hex_f6.Thm_GroundTheory_Automorphic_GodementJacquet_coe_centralUnif_pow_mul
import Theorems.hex_cf.hex_b5.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_invariant
import Theorems.hex_ed.hex_cb.Thm_GroundTheory_Automorphic_GodementJacquet_det_mem_integer
import Theorems.hex_1d.hex_28.Thm_GroundTheory_Automorphic_GodementJacquet_det_ne_zero
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_centralUnif_zpow_mul
import Theorems.hex_01.hex_a1.Thm_GroundTheory_Automorphic_GodementJacquet_ord_nonneg_of_mem_integer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {m : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsSchwartzBruhat
theorem _root_.solution {Ψ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΨ : IsSchwartzBruhat Ψ) :
    ∃ A : ℕ, ∀ g : GL (Fin m) F, Ψ (g : Matrix (Fin m) (Fin m) F) ≠ 0 →
      -((A : ℤ) * m) ≤ ordDet g := by
  obtain ⟨r, A, -, hA⟩ := hΨ.exists_invariant
  refine ⟨A, fun g hg => ?_⟩
  have h1 : 0 ≤ ordDet (centralUnif F m ^ (A : ℤ) * g) := by
    refine ord_nonneg_of_mem_integer (det_mem_integer fun i j => ?_) (det_ne_zero _)
    rw [coe_centralUnif_pow_mul, Matrix.smul_apply, smul_eq_mul]
    exact hA _ hg i j
  rw [ordDet_centralUnif_zpow_mul] at h1
  linarith
end IsSchwartzBruhat
end GroundTheory.Automorphic.GodementJacquet
