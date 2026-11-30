-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:50.100984+00:00
-- url     : https://prove2.me/submissions/3dd54655-1de1-40d7-90be-7c31b6d9eac4

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_fd.hex_14.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_levi_sub_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open Filter Topology LeviFormBoundaryTopology
open scoped ContDiff
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : CutoffStatement :=by
  intro e X _ A Θ u M hΘ hΘpsh hu hΘu hu0 hM uR
  obtain ⟨hR, -⟩ := ReciprocityTheory.AnForm.A.regMax_thm (Fin 2)
  obtain ⟨hcd, -, -, hb, hdom, -, htr, -⟩ := hR 1 one_pos
  have huR : ∀ y, uR y = ReciprocityTheory.AnForm.A.regMax 1 ![u y, -M] - 1 / 2 := fun _ => rfl
  have hvec : ∀ {S : Set (Fin e → ℂ)} {f g : (Fin e → ℂ) → ℝ}, ContDiffOn ℝ ∞ f S →
      ContDiffOn ℝ ∞ g S → ContDiffOn ℝ ∞ (fun y => ![f y, g y]) S := by
    intro S f g hf hg
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · simpa using hf
    · simpa using hg
  refine ⟨fun j => ?_, ?_, fun y => ?_, fun y hy => ?_⟩
  · show ContDiffOn ℝ ∞ (fun z => ReciprocityTheory.AnForm.A.regMax 1 ![u ((A.chart j).symm z), -M] - 1 / 2) _
    exact (hcd.comp_contDiffOn (hvec (hu j) contDiffOn_const)).sub contDiffOn_const
  · intro x j y hy w
    set c := A.chart j with hc
    let F0 : (Fin e → ℂ) → ℝ := fun z => Θ.φ x (c.symm z) + u (c.symm z)
    let F1 : (Fin e → ℂ) → ℝ := fun z => Θ.φ x (c.symm z) - M
    have heq : ((Θ + LocPot.ofFun uR).φ x ∘ c.symm) =
        fun z => ReciprocityTheory.AnForm.A.regMax 1 (fun k => ![F0, F1] k z) - 1 / 2 := by
      funext z
      show Θ.φ x (c.symm z) + (ReciprocityTheory.AnForm.A.regMax 1 ![u (c.symm z), -M] - 1 / 2) = _
      have h2 : (fun k => ![F0, F1] k z) = fun k => ![u (c.symm z), -M] k + Θ.φ x (c.symm z) := by
        funext k
        fin_cases k
        · simp [F0]; ring
        · simp [F1]; ring
      rw [h2, htr]
      ring
    rw [heq, levi_sub_const]
    have hU : IsOpen (c.target ∩ c.symm ⁻¹' Θ.U x) := c.isOpen_inter_preimage_symm (Θ.isOpen_U x)
    have hyU : y ∈ c.target ∩ c.symm ⁻¹' Θ.U x := ⟨hy.1, hy.2.1⟩
    have h2le : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hsm : ∀ k, ContDiffOn ℝ 2 (![F0, F1] k) (c.target ∩ c.symm ⁻¹' Θ.U x) := by
      intro k
      fin_cases k
      · exact (((hΘ.1 x j).add ((hu j).mono fun z hz => ⟨hz.1, trivial⟩))).of_le h2le
      · exact ((hΘ.1 x j).sub contDiffOn_const).of_le h2le
    refine ReciprocityTheory.AnForm.A.regMaxLevi_thm e (Fin 2) 1 _ (![F0, F1]) hU one_pos hsm y hyU w 0 ?_
    intro k
    fin_cases k
    · exact hΘu x j y hy w
    · show 0 ≤ levi (fun z => Θ.φ x (c.symm z) - M) y w
      rw [levi_sub_const]
      exact hΘpsh x j y hyU w
  · obtain ⟨h1, h2⟩ := hb ![u y, -M]
    have hge : -M ≤ ReciprocityTheory.AnForm.A.tmax ![u y, -M] := ReciprocityTheory.AnForm.A.le_tmax ![u y, -M] 1
    have hle : ReciprocityTheory.AnForm.A.tmax ![u y, -M] ≤ 0 := by
      refine ReciprocityTheory.AnForm.A.tmax_le fun k => ?_
      fin_cases k
      · simpa using hu0 y
      · simpa using hM
    rw [huR]
    constructor <;> linarith
  · rw [huR, hdom ![u y, -M] 0 ?_]
    · simp
    · intro k hk
      fin_cases k
      · exact absurd rfl hk
      · simp; linarith
end ReciprocityTheory.AnForm.P
