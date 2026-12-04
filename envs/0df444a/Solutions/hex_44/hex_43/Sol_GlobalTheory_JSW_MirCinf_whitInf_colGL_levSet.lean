-- Prove2me | solution 1 for GlobalTheory.JSW.MirCinf.whitInf_colGL_levSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:19:21.398934+00:00
-- url     : https://prove2.me/submissions/babe7f81-29c9-4d46-ab4e-1711c165e64b

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslate
import Theorems.hex_1b.hex_51.Thm_GlobalTheory_JSW_MirCinf_conj_colGL_unipB
import Theorems.hex_87.hex_c1.Thm_GlobalTheory_JSW_levSet_closed_subgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.JSW.MirCinf
theorem _root_.solution (ρ : Fin n) (hρ : (ρ : ℕ) + 1 < n) (W : GL (Fin n) (Cinf E) → ℂ) (hW : IsWhitInf W)
    (g : GL (Fin n) (Cinf E)) (hg : g ∈ levSetInf E n (ρ + 1)) (ξ : Fin n → Cinf E) (h : GL (Fin n) (Cinf E)) :
    W (g * (colGL (ρ + 1) ξ * h)) =
      (𝐞 (-∑ w, 2 * ((∑ j, rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E)) j * ξ j) w).re) : ℂ) * W (g * h) := by
  have hgi : g⁻¹ ∈ levSetInf E n (ρ + 1) := fun w => by
    rw [map_inv]; exact (levSet_closed_subgroup n (ρ + 1)).2.1 _ (hg w)
  obtain ⟨hmem, hsd⟩ := conj_colGL_unipB ρ hρ g (mem_levSetInf.1 hg) (mem_levSetInf.1 hgi) ξ
  have hgh : g * (colGL (ρ + 1) ξ * h) = (g * colGL (ρ + 1) ξ * g⁻¹) * (g * h) := by group
  rw [hgh, hW _ hmem, hsd]
  rfl
end GlobalTheory.JSW.MirCinf
