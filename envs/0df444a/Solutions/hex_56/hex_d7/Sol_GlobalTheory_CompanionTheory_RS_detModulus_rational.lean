-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.detModulus_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:00.370488+00:00
-- url     : https://prove2.me/submissions/6868099d-81ad-455d-b5ae-c5ceabb894e7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
import Theorems.hex_98.hex_37.Thm_GlobalTheory_CompanionTheory_RS_det_rationalEmbedding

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
theorem _root_.solution (γ : GL (Fin 2) ℚ) : Dt (dia2 γ) = 1 := by
  show md (GeneralLinearGroup.det (dia2 γ)) = 1
  rw [det_rationalEmbedding]
  show ((GroundTheory.Global.IdeleGroup.ideleModule ℚ
    (GroundTheory.Global.IdeleGroup.diagonal ℚ (GeneralLinearGroup.det γ)) : {r : ℝ // 0 < r}) : ℝ) = 1
  rw [GroundTheory.Global.IdeleGroup.ideleModule_diagonal]
  rfl
end GlobalTheory.CompanionTheory.RS
