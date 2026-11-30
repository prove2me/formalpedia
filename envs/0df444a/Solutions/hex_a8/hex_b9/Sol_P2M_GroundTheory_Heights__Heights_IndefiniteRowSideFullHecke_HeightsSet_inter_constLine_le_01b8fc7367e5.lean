-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_constLine_le_01b8fc7367e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:23:06.179876+00:00
-- url     : https://prove2.me/submissions/8b15eec5-2a22-44c4-875f-b0aa86aef154

import Mathlib
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_04.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Imports
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Theorems.hex_f6.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_constLine_57fa38cec3e1
import Theorems.hex_71.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isMultiHomog_chartMon_c8caae34c2c1
import Theorems.hex_17.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_chartMon_zero_9c1601a62faa
import Theorems.hex_84.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_exists_chartMon_notMem_e87367534077
import Theorems.hex_f5.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_ptsIntegral_const_ge_d546770bffdf
import Theorems.hex_20.hex_35.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_recR_one_9527d3491cff
import Theorems.hex_77.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_eq_recR_ad9a574aadac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → Geo.HermLine ι) → ℝ)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
theorem _root_.solution (hI : IsIntersectionFamily I) {W : Ideal (MRing ι)}
    (hW : IsArithVar W 1) {M : ℝ} (hM0 : 0 < M) (hM : 1 ≤ M) (hdeg : 0 < degC W) :
    I W 1 ![constLine M hM0] ≤ Real.log M * degC W := by
  obtain ⟨c, hc⟩ := exists_chartMon_notMem hW
  rw [inter_eq_recR I hI hW (isSmoothHerm_constLine M hM0) (d := 0) (fun k ↦ rfl)
    (isMultiHomog_chartMon c 0) (hc 0), chartMon_zero, recR_one]
  have h : logNorm (constLine (ι := ι) M hM0) 1 = fun _ ↦ -Real.log M := by
    funext z
    simp [logNorm, constLine, Real.log_inv]
  unfold arInt
  rw [h]
  have := ptsIntegral_const_ge W (fun j z ↦ Real.log (((Fin.elim0 : Fin 0 → Geo.HermLine ι) j).h z))
    (neg_nonpos.mpr (Real.log_nonneg hM)) hdeg
  linarith
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
