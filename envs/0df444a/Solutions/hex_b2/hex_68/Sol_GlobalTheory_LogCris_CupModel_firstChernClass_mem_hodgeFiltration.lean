-- Prove2me | solution 1 for GlobalTheory.LogCris.CupModel.firstChernClass_mem_hodgeFiltration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:37:02.314561+00:00
-- url     : https://prove2.me/submissions/c18074ac-2165-43e3-b404-cbe51f8269de

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
import Theorems.hex_c0.hex_70.Thm_GlobalTheory_LogCris_CupModel_isDPLog_mem
import Theorems.hex_16.hex_8f.Thm_GlobalTheory_LogCris_Thick_J_le_pdPow_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
variable {b : Base} {L : b.Fun}
namespace GlobalTheory.LogCris.CupModel
theorem _root_.solution {E : LB L} {z : H L 2} (h : IsFirstChernClassOfLineBundle E z) : z ∈ Fil L 2 1 := by
  obtain ⟨u, ℓ, -, hℓ, rfl⟩ := h
  exact ⟨ℓ, rfl, fun s => Thick.J_le_pdPow_one _ (isDPLog_mem _ (hℓ s))⟩
end GlobalTheory.LogCris.CupModel
