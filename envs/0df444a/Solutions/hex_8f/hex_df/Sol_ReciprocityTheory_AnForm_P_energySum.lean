-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.energySum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:10.210266+00:00
-- url     : https://prove2.me/submissions/91e21ded-fb12-4267-849b-3805d6d83378

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Theorems.hex_20.hex_be.Thm_ReciprocityTheory_AnForm_P_mixFam_zero
import Theorems.hex_41.hex_62.Thm_ReciprocityTheory_AnForm_P_energyStep
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : EnergySumStatement := by
  intro e X _ _ _ A Φ w hΦ hw hΦp hΦwp
  have hmono : ∀ i, i ≤ e → mInt A (mixFam e i Φ w) w ≤ mInt A (fun _ => Φ) w := by
    intro i
    induction i with
    | zero => intro _; rw [mixFam_zero]
    | succ i ih =>
      intro hi
      exact (energyStep A Φ w hΦ hw hΦp hΦwp i hi).trans (ih (by omega))
  calc ∑ i ∈ Finset.range (e + 1), mInt A (mixFam e i Φ w) w
      ≤ ∑ i ∈ Finset.range (e + 1), mInt A (fun _ => Φ) w :=
        Finset.sum_le_sum fun i hi => hmono i (by simpa [Nat.lt_succ_iff] using hi)
    _ = ((e : ℝ) + 1) * mInt A (fun _ => Φ) w := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
end ReciprocityTheory.AnForm.P
