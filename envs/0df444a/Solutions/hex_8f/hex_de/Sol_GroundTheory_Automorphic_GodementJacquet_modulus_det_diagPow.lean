-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.modulus_det_diagPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:33:39.85114+00:00
-- url     : https://prove2.me/submissions/5816acc0-dbdc-4ec9-9d21-2ff89f88b2ea

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
import Theorems.hex_67.hex_41.Thm_GroundTheory_Automorphic_GodementJacquet_modulus_prod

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
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Fin n → ℤ) :
    LocalField.modulus ((Cartan.diagPow F n μ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      ∏ i, LocalField.modulus ((uniformizer F : F) ^ μ i) := by
  rw [Cartan.coe_diagPow, Matrix.det_diagonal, modulus_prod]
end GroundTheory.Automorphic.GodementJacquet
