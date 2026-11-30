-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_term_bound_325aab8cf6d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:23:38.821153+00:00
-- url     : https://prove2.me/submissions/a77a46ed-28a6-4be3-bf78-305e6085fc60

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous
import Theorems.hex_20.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsSq_nonneg_577eeb701de5
import Theorems.hex_9d.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_coef_bound_7127bf50b4a6
import Theorems.hex_07.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_maDens_sheet_6cb3c9a0f6fc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassContinuous
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.SliceRegMassContinuous
theorem _root_.solution {D : ℕ} (h : HermNorm n) (u : Fin n → ℂ) {ε δ K C a : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (ha : |a| ≤ C) {s : (Fin (D + 1) → ℂ) → Fin n → ℂ} {U : Set (Fin (D + 1) → ℂ)} {y : Fin (D + 1) → ℂ}
    (hU : IsOpen U) (hyU : y ∈ U) (hs : DifferentiableOn ℂ s U) (hs0 : s y ≠ 0)
    (hK : |ReciprocityTheory.AnForm.maDens (Fin.cons (fsSq h u ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
            K * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ∧
          |ReciprocityTheory.AnForm.maDens (Fin.cons (fun z => fsSq h u (s z) ^ 2 / 2)
              fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
            K * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y|) :
    |a * ReciprocityTheory.AnForm.maDens (Fin.cons (fsLogReg h u ε ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
      C * ((δ⁻¹ + (δ ^ 2)⁻¹) * K) *
        |1 * ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| := by
  rw [maDens_sheet h u (hδ.trans_le hδε) _ hU hyU hs hs0, abs_mul, one_mul]
  obtain ⟨hA, hB⟩ := coef_bound (fsSq_nonneg h u (s y)) hδ hδε
  have hC0 : 0 ≤ C := (abs_nonneg _).trans ha
  set Mω := ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y
  set M₁ := ReciprocityTheory.AnForm.maDens (Fin.cons (fsSq h u ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y
  set M₂ := ReciprocityTheory.AnForm.maDens (Fin.cons (fun z => fsSq h u (s z) ^ 2 / 2)
    fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y
  have hin : |coefA (fsSq h u (s y)) ε * M₁ - coefB (fsSq h u (s y)) ε * M₂| ≤
      δ⁻¹ * (K * |Mω|) + (δ ^ 2)⁻¹ * (K * |Mω|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hA hK.1 (abs_nonneg _) (by positivity))
      (mul_le_mul hB hK.2 (abs_nonneg _) (by positivity))
  calc |a| * _ ≤ C * (δ⁻¹ * (K * |Mω|) + (δ ^ 2)⁻¹ * (K * |Mω|)) := mul_le_mul ha hin (abs_nonneg _) hC0
    _ = _ := by ring
end GroundTheory.Heights₂.Heights.SliceRegMassContinuous
