-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_isPotential_tupleOfList_3a5216c536f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:41.685555+00:00
-- url     : https://prove2.me/submissions/b58f3c4a-ead3-4c88-a3a1-e155f047c5cd

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_59.hex_6e.Thm_ReciprocityTheory_AnForm_M_st_smooth_const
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution {d : ℕ} (A : FinHolAtlas d X) {n : ℕ} {L : List (LocPot X)}
    (hL : ∀ x ∈ L, IsPotential A x) (i : Fin n) : IsPotential A (tupleOfList n L i) := by
  unfold tupleOfList
  rw [List.getD_eq_getElem?_getD]
  cases h : L[(i : ℕ)]? with
  | none => simpa using isPotential_ofFun A _ (st_smooth_const A 0)
  | some x => simpa using hL x (List.mem_of_getElem? h)
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
