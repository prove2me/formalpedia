-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.levi_simple_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:45.793176+00:00
-- url     : https://prove2.me/submissions/2cfd634d-0ebb-4f44-aa4b-d3175a8326e9

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_b7.hex_03.Thm_ReciprocityTheory_AnForm_P_fsGk_data
import Theorems.hex_cb.hex_16.Thm_ReciprocityTheory_AnForm_M_projLine_leviForm_radial_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {F : (Fin 1 → ℂ) → ℝ} {y : Fin 1 → ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (k : Fin 2) (hk : k = 1 → y 0 ≠ 0) (hF : ∀ᶠ w in 𝓝 y, F w = a * fsGk k (fsQ w) + b)
    (v : Fin 1 → ℂ) : 0 ≤ levi F y v := by
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = ‖y 0‖ ^ 2 := ⟨_, rfl⟩
  have hq : 0 ≤ q := by
    rw [hq_def]
    positivity
  have hkq : k = 1 → 0 < q := fun h => by
    rw [hq_def]
    exact pow_pos (norm_pos_iff.mpr (hk h)) 2
  obtain ⟨Gk', Gk'', hkd, hkd2, hkid⟩ := fsGk_data k hq hkq
  have hG : ∀ᶠ t in 𝓝 q, HasDerivAt (fun t => a * fsGk k t + b) (a * Gk' t) t :=
    hkd.mono fun t h1 => (h1.const_mul a).add_const b
  have hG2 : HasDerivAt (fun t => a * Gk' t) (a * Gk'') q := hkd2.const_mul a
  have hnn : 0 ≤ a * Gk'' * q + a * Gk' q := by
    have e : a * Gk'' * q + a * Gk' q = a * (q * Gk'' + Gk' q) := by ring
    rw [e, hkid]
    exact mul_nonneg ha (by positivity)
  subst hq_def
  exact projLine_leviForm_radial_nonneg (hF.mono fun w hw => by rw [hw]; rfl) hG hG2 hnn v
end ReciprocityTheory.AnForm.P
