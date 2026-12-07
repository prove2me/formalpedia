-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.re_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:31.374333+00:00
-- url     : https://prove2.me/submissions/1a6bffdb-c829-48fc-aacc-a52dfefcc8b2

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB
namespace GlobalTheory.CompanionTheory.ParsC.GaussB
theorem _root_.solution (c u : ℂ) : |((starRingEnd ℂ) c * u).re| ≤ ‖c‖ * ‖u‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
end GlobalTheory.CompanionTheory.ParsC.GaussB
