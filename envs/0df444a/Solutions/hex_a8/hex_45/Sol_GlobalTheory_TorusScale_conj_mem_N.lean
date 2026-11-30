-- Prove2me | solution 1 for GlobalTheory.TorusScale.conj_mem_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:38:07.881575+00:00
-- url     : https://prove2.me/submissions/197e0138-ae02-4e91-aa4a-254f917a0a32

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Theorems.hex_69.hex_82.Thm_GlobalTheory_TorusScale_diag_inv
import Theorems.hex_8b.hex_09.Thm_GlobalTheory_TorusScale_conj_diag
import Theorems.hex_0d.hex_b8.Thm_GlobalTheory_TorusScale_diag_mem_UH
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TorusScale
variable {k r : ℕ}
namespace GlobalTheory.TorusScale
theorem _root_.solution (d : Fin (2 * r + k + 1) → ℂ) (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, Hpk k r i j ≠ 0 → star (d i) * d j = 1) {n : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hn : n ∈ Nset k r) : diagonal d * n * (diagonal d)⁻¹ ∈ Nset k r := by
  obtain ⟨h1, h2, h3⟩ := hn
  refine ⟨?_, fun a i hi => ?_, fun i j a b c => ?_⟩
  · refine Pv.Frames.UH_mul (Pv.Frames.UH_mul (diag_mem_UH d h) h1) ?_
    rw [diag_inv d hd]
    refine diag_mem_UH _ fun i j hij => ?_
    rw [star_inv₀, ← mul_inv, h i j hij, inv_one]
  · rw [conj_diag d hd, h2 a i hi]
    split_ifs with e
    · rw [e, mul_one, mul_inv_cancel₀ (hd _)]
    · ring
  · rw [conj_diag d hd, h3 i j a b c]
    split_ifs with e
    · rw [e, mul_one, mul_inv_cancel₀ (hd _)]
    · ring
end GlobalTheory.TorusScale
