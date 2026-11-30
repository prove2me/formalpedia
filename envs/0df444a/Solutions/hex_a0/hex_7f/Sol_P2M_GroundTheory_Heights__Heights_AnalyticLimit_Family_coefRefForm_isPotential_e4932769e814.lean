-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefRefForm_isPotential_e4932769e814
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:13:04.450552+00:00
-- url     : https://prove2.me/submissions/b0e5b457-986c-4460-aaab-bfb85483e4c6

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_c2.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPotential_lincomb_671d16cf4f90
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul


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
theorem _root_.solution (F : Family A) {a : LocPot X} (ha : IsPotential A a)
    (x : Option (Fin F.m) → ℝ) : IsPotential A (F.coefRefForm a x) :=
  isPotentialAdd A _ _ (isPotential_lincomb _ _ _ fun i => (F.R i).θ_pot)
    (isPotentialRsmul A _ a ha)
end Family
end GroundTheory.Heights₂.Heights.AnalyticLimit
