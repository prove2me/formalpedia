-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.mInt_update_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:46.856717+00:00
-- url     : https://prove2.me/submissions/bf3a9a2c-6312-4fa4-ae1c-7251acb74884

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Theorems.hex_24.hex_44.Thm_ReciprocityTheory_AnForm_P_mInt_update_eq
import Theorems.hex_81.hex_2a.Thm_ReciprocityTheory_AnForm_M_byPartsNonpos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : MIntUpdateNonposStatement := by
  intro e X _ _ _ A F k v hv hF hpsh
  have hΦ : ∀ i, IsPotential A (Fin.tail (F ∘ Equiv.swap 0 k) i) := fun i => hF _
  have hne : ∀ i : Fin e, Equiv.swap 0 k i.succ ≠ k := by
    intro i
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    exact Fin.succ_ne_zero i
  have hΦp : ∀ i, IsPsh A (Fin.tail (F ∘ Equiv.swap 0 k) i) := fun i => hpsh _ (hne i)
  rw [mInt_update_eq]
  exact byPartsNonpos A v hv _ hΦ hΦp
end ReciprocityTheory.AnForm.P
