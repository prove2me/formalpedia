-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.modulus_eq_one_of_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:37.251347+00:00
-- url     : https://prove2.me/submissions/6d5d3700-3e10-474c-857a-40b7954b505f

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
import Theorems.hex_66.hex_b1.Thm_GroundTheory_LocalField_modulus_eq_one_iff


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
theorem _root_.solution {x : F} (hx : x ≠ 0) (h : LocalField.ord x = 0) :
    LocalField.modulus x = 1 :=
  LocalField.modulus_eq_one_iff.2 ⟨hx, h⟩
end GroundTheory.Automorphic.GodementJacquet
