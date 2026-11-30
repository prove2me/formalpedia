-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.integral_log_densV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:44.923301+00:00
-- url     : https://prove2.me/submissions/9a5f7676-d8ad-4b12-be3b-4476ea8e74d8

import Definitions.hex_2d.hex_cb.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContDiffOfContDiffOnZeroOff
import Definitions.hex_b1.hex_c4.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LogInt
import Definitions.hex_ac.hex_84.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenCoord
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_31.hex_2a.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HasCompactSupportCompHypInclAt
import Theorems.hex_57.hex_d2.Thm_ReciprocityTheory_AnForm_A_integral_gReg_eq
import Theorems.hex_7f.hex_62.Thm_ReciprocityTheory_AnForm_A_hDens_props
import Theorems.hex_3e.hex_e6.Thm_ReciprocityTheory_AnForm_A_logCoordLocInt_thm
import Theorems.hex_85.hex_33.Thm_ReciprocityTheory_AnForm_A_maDens_cons_continuous
import Theorems.hex_92.hex_8c.Thm_ReciprocityTheory_AnForm_A_maDens_cons_hasCompactSupport
import Theorems.hex_03.hex_3c.Thm_ReciprocityTheory_AnForm_A_psiRef_contDiff
import Theorems.hex_81.hex_8c.Thm_ReciprocityTheory_AnForm_A_tendsto_integral_gReg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution (i : Fin (n + 1)) {U : Set (Fin (n + 1) → ℂ)}
    {v : (Fin (n + 1) → ℂ) → ℝ} {φ : Fin n → (Fin (n + 1) → ℂ) → ℝ} (hp : PoincareLelongData U v φ) :
    ∫ z, Real.log ‖z i‖ * densV v φ z =
      ∫ z, Real.log ‖z i‖ * maDens (Fin.cons (hDens i v φ) (psiRef n)) z := by
  obtain ⟨hh, hhc⟩ := hDens_props i hp
  have hlog := logCoordLocInt_thm (n + 1) i
  have t1 := tendsto_integral_gReg i (densV v φ)
    (maDens_cons_continuous hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2)
    (maDens_cons_hasCompactSupport hp.2.2.1 φ) hlog
  have t2 := tendsto_integral_gReg i (maDens (Fin.cons (hDens i v φ) (psiRef n)))
    (maDens_cons_continuous isOpen_univ hh (Set.subset_univ _)
      fun k => (psiRef_contDiff k).contDiffOn)
    (maDens_cons_hasCompactSupport hhc _) hlog
  exact tendsto_nhds_unique t1 (t2.congr fun k => (integral_gReg_eq i hp (by positivity)).symm)
end ReciprocityTheory.AnForm.A
