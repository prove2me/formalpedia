-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.coe_centralUnif_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:22:16.973164+00:00
-- url     : https://prove2.me/submissions/61b520b6-7a2f-4c0d-87ad-d223da8e5f05

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Theorems.hex_a5.hex_5b.Thm_GroundTheory_Automorphic_GodementJacquet_coe_centralUnif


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
theorem _root_.solution (A : ℕ) (g : GL (Fin m) F) :
    ((centralUnif F m ^ (A : ℤ) * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) =
      (uniformizer F : F) ^ A • (g : Matrix (Fin m) (Fin m) F) := by
  rw [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, coe_centralUnif, smul_pow, one_pow,
    smul_mul_assoc, one_mul]
end GroundTheory.Automorphic.GodementJacquet
