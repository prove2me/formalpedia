-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.log_norm_integral_at_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:12:33.817368+00:00
-- url     : https://prove2.me/submissions/61d5238d-0d07-4608-a50d-bda8b7aeaaa7

import Definitions.hex_2d.hex_cb.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContDiffOfContDiffOnZeroOff
import Definitions.hex_b1.hex_c4.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LogInt
import Definitions.hex_ac.hex_84.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenCoord
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_31.hex_2a.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HasCompactSupportCompHypInclAt
import Theorems.hex_80.hex_e6.Thm_ReciprocityTheory_AnForm_A_integral_log_densV_eq
import Theorems.hex_7f.hex_d6.Thm_ReciprocityTheory_AnForm_A_integral_log_maDens_psiRef
import Theorems.hex_fd.hex_9c.Thm_ReciprocityTheory_AnForm_A_v_densHypAt_eq
import Theorems.hex_8d.hex_cb.Thm_ReciprocityTheory_AnForm_A_continuous_hypInclAt
import Theorems.hex_6b.hex_44.Thm_ReciprocityTheory_AnForm_A_hasCompactSupport_comp_hypInclAt
import Theorems.hex_9d.hex_58.Thm_ReciprocityTheory_AnForm_A_kDens_mul
import Theorems.hex_7f.hex_62.Thm_ReciprocityTheory_AnForm_A_hDens_props
import Theorems.hex_3e.hex_e6.Thm_ReciprocityTheory_AnForm_A_logCoordLocInt_thm
import Theorems.hex_85.hex_33.Thm_ReciprocityTheory_AnForm_A_maDens_cons_continuous
import Theorems.hex_92.hex_8c.Thm_ReciprocityTheory_AnForm_A_maDens_cons_hasCompactSupport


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
theorem _root_.solution (n : ℕ) (i : Fin (n + 1)) (U : Set (Fin (n + 1) → ℂ))
    (v : (Fin (n + 1) → ℂ) → ℝ) (φ : Fin n → (Fin (n + 1) → ℂ) → ℝ) (hp : PoincareLelongData U v φ) :
    Integrable (fun z => Real.log ‖z i‖ * densV v φ z) volume ∧
    Integrable (fun w => v (hypInclAt i w) * densHypAt i φ w) volume ∧
    ∫ z, Real.log ‖z i‖ * densV v φ z = ∫ w, v (hypInclAt i w) * densHypAt i φ w := by
  obtain ⟨hh, hhc⟩ := hDens_props i hp
  have hcont : Continuous (densV v φ) := maDens_cons_continuous hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2
  have hcs : HasCompactSupport (densV v φ) := maDens_cons_hasCompactSupport hp.2.2.1 φ
  have hR : (fun w => v (hypInclAt i w) * densHypAt i φ w) =
      fun w => ((n.factorial : ℝ) * (2 / Real.pi) ^ n) * hDens i v φ (hypInclAt i w) :=
    funext (v_densHypAt_eq i hp)
  have hRi : Integrable (fun w : Fin n → ℂ => hDens i v φ (hypInclAt i w)) :=
    (hh.continuous.comp (continuous_hypInclAt i)).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_hypInclAt i hhc)
  refine ⟨?_, ?_, ?_⟩
  · have := (logCoordLocInt_thm (n + 1) i).integrable_smul_left_of_hasCompactSupport hcont hcs
    simpa [smul_eq_mul, mul_comm] using this
  · rw [hR]; exact hRi.const_mul _
  · rw [integral_log_densV_eq i hp, integral_log_maDens_psiRef i (hh.of_le (by norm_num)) hhc, hR,
      integral_const_mul, ← kDens_mul]
    simp only [hypInclAt]
    ring
end ReciprocityTheory.AnForm.A
