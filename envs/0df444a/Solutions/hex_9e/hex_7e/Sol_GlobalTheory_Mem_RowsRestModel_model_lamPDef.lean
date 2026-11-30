-- Prove2me | solution 1 for GlobalTheory.Mem.RowsRestModel.model_lamPDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:11:35.427856+00:00
-- url     : https://prove2.me/submissions/aed9ecd5-1319-416e-b939-02eb54191803

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsRestModel
open Formalism.BasicNotions NumberField
variable {B : Base}
namespace GlobalTheory.Mem.RowsRestModel
theorem _root_.solution {C : Cols B} {d : C.Tup → ℕ} (h : Fits C d) (n n₀ a : ℕ) :
    Rows.LamPDef (model h n n₀ a).what₂ := by
  intro μ j _ _ σ x _
  show (LinearMap.id : Eu a →ₗ[ℂ] Eu a) (LinearMap.adjoint (LinearMap.id : Eu a →ₗ[ℂ] Eu a) x) = ((1 : ℝ) : ℂ) • (show Eu a from x)
  rw [LinearMap.adjoint_id, Complex.ofReal_one, one_smul]
  rfl
end GlobalTheory.Mem.RowsRestModel
