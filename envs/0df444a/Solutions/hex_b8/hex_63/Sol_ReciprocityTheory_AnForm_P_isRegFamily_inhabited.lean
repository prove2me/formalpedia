-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.isRegFamily_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:08:52.071897+00:00
-- url     : https://prove2.me/submissions/3749fe48-9f1c-4701-bd82-b0f6b2f65177

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Theorems.hex_1d.hex_60.Thm_ReciprocityTheory_AnForm_P_tuo_of_eventually
import Theorems.hex_d0.hex_6b.Thm_ReciprocityTheory_AnForm_A_two_le_inf
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_e4.hex_13.Thm_ReciprocityTheory_AnForm_P_ell_ge
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_e9.hex_e4.Thm_ReciprocityTheory_AnForm_P_one_le_exp_one
import Theorems.hex_b8.hex_2a.Thm_ReciprocityTheory_AnForm_P_two_le_inf
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : IsRegFamilyInhabitStatement := by
  intro e X _ A Θ L s hΘ hpos hL
  have hT : (0 : ℝ) < Real.exp (-Real.exp 1) := Real.exp_pos _
  have hT1 : Real.exp (-Real.exp 1) < 1 := (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (Real.exp_pos _)))
  have hεnn : ∀ t, 0 < t → t ≤ Real.exp (-Real.exp 1) → 0 ≤ epsT 1 t := by
    intro t ht ht0
    have h1 : Real.exp 1 ≤ Real.log (1 / t) := ell_ge ht ht0
    have h2 : 0 ≤ Real.log (Real.log (1 / t)) :=
      Real.log_nonneg (by linarith [one_le_exp_one])
    unfold epsT
    rw [one_mul]
    exact div_nonneg h2 (by linarith [Real.exp_pos 1])
  have hlog : ∀ t, 0 < t → t ≤ Real.exp (-Real.exp 1) → 0 ≤ Real.log (Real.log (1 / t)) := by
    intro t ht ht0
    have h1 : Real.exp 1 ≤ Real.log (1 / t) := ell_ge ht ht0
    exact Real.log_nonneg (by linarith [one_le_exp_one])
  refine ⟨⟨hT, hT1, fun t ht ht0 => ?_⟩, fun j K _ _ => ⟨?_, ?_, ?_⟩⟩
  · have hε := hεnn t ht ht0
    have hr3 : 0 ≤ t ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ht.le _
    refine ⟨fun j => contDiffOn_const, fun _ => zero_le_one, fun _ _ => le_refl _,
      fun _ => by linarith [hlog t ht ht0], ?_, fun _ _ _ => by linarith,
      fun y _ => ?_, fun t' htt' ht0' _ => ?_⟩
    · intro x j y hy w
      have hyD : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Θ.U x := ⟨hy.1, hy.2.2⟩
      have hc : ContDiffAt ℝ 2 (Θ.φ x ∘ (A.chart j).symm) y :=
        ((hΘ.1 x j).contDiffAt (((A.chart j).isOpen_inter_preimage_symm
          (Θ.isOpen_U x)).mem_nhds hyD)).of_le two_le_inf
      have h0 : 0 ≤ levi (Θ.φ x ∘ (A.chart j).symm) y w := by
        by_cases hw : w = 0
        · rw [hw, levi_zero]
        · exact (hpos x j y hyD w hw).le
      show 0 ≤ levi (fun z => Θ.φ x ((A.chart j).symm z) + 0 +
        epsT 1 t * Θ.φ x ((A.chart j).symm z)) y w
      simp only [add_zero]
      rw [levi_add_smul (f := fun z => Θ.φ x ((A.chart j).symm z))
        (g := fun z => Θ.φ x ((A.chart j).symm z)) (epsT 1 t) hc hc w]
      have := mul_nonneg hε h0
      exact add_nonneg h0 this
    · have h1 : Real.exp 1 ≤ rW L s y := by
        have := hL y; unfold rW; linarith
      have := mul_nonneg hε (le_trans (Real.exp_pos 1).le h1)
      linarith
    · have := hεnn t' (lt_of_lt_of_le ht htt') ht0'
      linarith
  · exact tuo_of_eventually (Eventually.of_forall fun _ _ _ => rfl)
  · exact tuo_of_eventually (Eventually.of_forall fun _ _ _ => rfl)
  · exact tuo_of_eventually (Eventually.of_forall fun _ _ _ => rfl)
end ReciprocityTheory.AnForm.P
