-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.detPow_inv_mul_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:20:41.028761+00:00
-- url     : https://prove2.me/submissions/fbce0318-f0c2-4b4a-bd7c-03b73e66cf4d

import Mathlib
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
import Theorems.hex_e7.hex_bd.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_mul
import Theorems.hex_63.hex_7b.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_of_mem_integralGL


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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {y : GL (Fin n) F} (hy : y ∈ integralGL F n) (g : GL (Fin n) F)
    (s : ℂ) : detPow (y⁻¹ * g) s = detPow g s := by
  rw [detPow_mul, detPow_of_mem_integralGL ((integralGL F n).inv_mem hy), one_mul]
end GroundTheory.Automorphic.GodementJacquet
