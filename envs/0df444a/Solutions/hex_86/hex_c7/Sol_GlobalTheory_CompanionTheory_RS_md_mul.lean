-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.md_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:33:23.433256+00:00
-- url     : https://prove2.me/submissions/4c099f28-2de1-433c-b4d8-791e2895e97a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RS
theorem _root_.solution (a b : Jd) : md (a * b) = md a * md b := by
  show ((GroundTheory.Global.IdeleGroup.ideleModule ℚ (a * b) : {r : ℝ // 0 < r}) : ℝ) =
    ((GroundTheory.Global.IdeleGroup.ideleModule ℚ a : {r : ℝ // 0 < r}) : ℝ) *
      ((GroundTheory.Global.IdeleGroup.ideleModule ℚ b : {r : ℝ // 0 < r}) : ℝ)
  rw [map_mul]
  rfl
end GlobalTheory.CompanionTheory.RS
