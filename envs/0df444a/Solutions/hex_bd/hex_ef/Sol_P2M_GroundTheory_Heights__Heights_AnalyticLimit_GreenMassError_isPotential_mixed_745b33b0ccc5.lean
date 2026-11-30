-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_isPotential_mixed_745b33b0ccc5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:41:19.629845+00:00
-- url     : https://prove2.me/submissions/3016a989-44c2-4a80-9fcc-11b5bd041ee1

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
import Theorems.hex_72.hex_43.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_isPotential_alt_c652c106eeb2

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
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {D : ℕ} {W : Type} [TopologicalSpace W]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
theorem _root_.solution (S : UIData D W) {t : ℝ} (ht : 0 < t) (h0t : S.ell₀ ≤ ell t) (a : ℕ)
    (i : Fin (D + 1)) : IsPotential S.A (mixedForms S.Om.pot (S.T t) a i) := by
  unfold mixedForms
  split_ifs
  · exact isPotential_alt S ht h0t i
  · exact S.Om.isPot
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
