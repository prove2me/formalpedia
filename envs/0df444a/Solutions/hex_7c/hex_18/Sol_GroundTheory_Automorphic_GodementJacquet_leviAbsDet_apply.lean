-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.leviAbsDet_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:34.350134+00:00
-- url     : https://prove2.me/submissions/170e4bee-f769-4669-95c0-b41fc0145192

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar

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
theorem _root_.solution (m : levi F n β) :
    leviAbsDet β m = LocalField.modulus (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det) :=
  rfl
end GroundTheory.Automorphic.GodementJacquet
