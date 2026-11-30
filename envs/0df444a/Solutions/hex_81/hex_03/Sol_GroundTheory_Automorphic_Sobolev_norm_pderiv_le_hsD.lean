-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_pderiv_le_hsD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:10:53.405279+00:00
-- url     : https://prove2.me/submissions/206e3515-a34d-40cf-a8cb-7b250dca30ab

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_85.hex_70.Thm_GroundTheory_Automorphic_Sobolev_exists_mdir_eq_ev
import Theorems.hex_87.hex_00.Thm_GroundTheory_Automorphic_Sobolev_norm_pdT_le_hsD
import Theorems.hex_26.hex_ec.Thm_GroundTheory_Automorphic_Sobolev_dT_apply
import Theorems.hex_f9.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖pderiv α v x‖ ≤ hsD (mabs α) v x := by
  obtain ⟨J, hJ⟩ := exists_mdir_eq_ev α
  have : pderiv α v x = pdT J v x := by
    rw [pderiv_eq_dT, pdT, dT_apply, dT_apply]
    congr 1
    exact funext hJ
  rw [this]
  exact norm_pdT_le_hsD J x
end GroundTheory.Automorphic.Sobolev
