-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefWeight_smooth_e60ff7c5822c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:43.10891+00:00
-- url     : https://prove2.me/submissions/4bd18d4f-620a-40fd-b659-d575b7a3e0b1

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_59.hex_6e.Thm_ReciprocityTheory_AnForm_M_st_smooth_const
import Theorems.hex_04.hex_0b.Thm_ReciprocityTheory_AnForm_M_st_smooth_mul
import Theorems.hex_91.hex_8b.Thm_ReciprocityTheory_AnForm_M_st_smooth_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace Family
theorem _root_.solution (F : Family A) (x : Option (Fin F.m) → ℝ) {t : ℝ}
    (ht : F.Admissible t) : A.Smooth (F.coefWeight x t) :=
  st_smooth_sum A Finset.univ fun i =>
    st_smooth_mul A (st_smooth_const A (x (some i))) ((F.sys i).smooth t ht.1 (ht.2 i))
end Family
end GroundTheory.Heights₂.Heights.AnalyticLimit
