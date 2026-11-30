-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_replicate_7a8c2ea6ce9b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:27.247274+00:00
-- url     : https://prove2.me/submissions/44d57792-b35e-4178-9858-dcfa566c2140

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle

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
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution {d : ℕ} (A : FinHolAtlas d X) {P : LocPot X} (hP : IsPotential A P) (k : ℕ) :
    ∀ x ∈ List.replicate k P, IsPotential A x := fun _ hx => (List.eq_of_mem_replicate hx) ▸ hP
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
