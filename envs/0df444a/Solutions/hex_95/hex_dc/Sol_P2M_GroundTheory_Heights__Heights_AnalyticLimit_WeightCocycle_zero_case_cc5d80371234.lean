-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_zero_case_cc5d80371234
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:52.681764+00:00
-- url     : https://prove2.me/submissions/374b3af1-cb11-4608-adeb-f78143c2039a

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont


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
variable [CompactSpace X] [T2Space X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution (A : FinHolAtlas 0 X) (Φ Ψ Θ : Fin 0 → LocPot X) {u v : X → ℝ}
    (cu : Continuous u) (cv : Continuous v) :
    mInt A Φ u - mInt A Ψ v = mInt A Θ (fun z => u z - v z) := by
  rw [Subsingleton.elim Ψ Φ, Subsingleton.elim Θ Φ]
  have hΦ : ∀ i, IsPotential A (Φ i) := fun i => i.elim0
  have h := mIntLinear A Φ hΦ (-1) v u (mIntegrableCont A Φ hΦ v cv) (mIntegrableCont A Φ hΦ u cu)
  have hfun : (fun z => u z - v z) = fun z => -1 * v z + u z := by
    funext z
    ring
  rw [hfun, h]
  ring
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
