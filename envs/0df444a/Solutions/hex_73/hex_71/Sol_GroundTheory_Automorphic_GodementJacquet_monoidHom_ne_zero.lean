-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.monoidHom_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:39:36.937405+00:00
-- url     : https://prove2.me/submissions/a1365544-59ae-46ab-aa1e-4f2d865f2305

import Mathlib
import Definitions.hex_68.hex_1d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedTensor
import Definitions.hex_49.hex_88.Def_GroundTheory_AutomorphicForms_InductionParabolicLocal
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic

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
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {G : Type*} [Group G] (χ : G →* ℝ≥0) (g : G) : χ g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (map_mul_eq_one χ (mul_inv_cancel g))
end GroundTheory.Automorphic.GodementJacquet
