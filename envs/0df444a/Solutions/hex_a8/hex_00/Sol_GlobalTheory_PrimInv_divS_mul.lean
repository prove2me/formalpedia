-- Prove2me | solution 1 for GlobalTheory.PrimInv.divS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:07:04.620817+00:00
-- url     : https://prove2.me/submissions/e9515102-156e-4e05-884f-9d8ef07c88bd

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_4a.hex_e7.Thm_GlobalTheory_PrimInv_coeff_mul_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {A : ValuationSubring Ω}
namespace GlobalTheory.PrimInv
theorem _root_.solution {c d : Ω} {Y Z : HahnSeries ℚ Ω} (hY : DivS A c Y) (hZ : DivS A d Z) : DivS A (c * d) (Y * Z) :=
  coeff_mul_of Y Z (fun a => ∃ z ∈ A, a = c * z) (fun a => ∃ z ∈ A, a = d * z) (fun a => ∃ z ∈ A, a = c * d * z)
    ⟨0, zero_mem A, by simp⟩ (fun _ _ ⟨z, hz, e⟩ ⟨w, hw, f⟩ => ⟨z + w, add_mem hz hw, by rw [e, f]; ring⟩)
    hY hZ (fun _ _ ⟨z, hz, e⟩ ⟨w, hw, f⟩ => ⟨z * w, mul_mem hz hw, by rw [e, f]; ring⟩)
end GlobalTheory.PrimInv
