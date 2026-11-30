-- Prove2me | solution 1 for GlobalTheory.Mem.RowsRestModel.fits_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:49:32.832066+00:00
-- url     : https://prove2.me/submissions/6899ecc2-7a17-43d6-8f10-2a052d8a89b5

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
theorem _root_.solution {C : Cols B} (W : RowsRest B C) : Fits C (fun μ => Module.finrank ℂ (W.Amb μ)) where
  mt0 u := ⟨(W.eMt0 u).trans (stdOrthonormalBasis ℂ (W.Amb C.mu0)).repr.toLinearEquiv⟩
  mtTw u μ := ⟨(W.eMtTw u μ).trans (stdOrthonormalBasis ℂ (W.Amb μ)).repr.toLinearEquiv⟩
  herm u x y := by
    obtain ⟨a, rfl⟩ := (W.eMu u).surjective x
    obtain ⟨b, rfl⟩ := (W.eMu u).surjective y
    rw [← W.eMu_isom, ← W.eMu_isom, inner_conj_symm]
  pos u x := by
    obtain ⟨a, rfl⟩ := (W.eMu u).surjective x
    rw [← W.eMu_isom]
    exact inner_self_nonneg (𝕜 := ℂ)
  defn u x h := by
    obtain ⟨a, rfl⟩ := (W.eMu u).surjective x
    rw [← W.eMu_isom, inner_self_eq_zero] at h
    rw [h, map_zero]
end GlobalTheory.Mem.RowsRestModel
