-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CenTheta.RealCentral.rWR_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:45.24443+00:00
-- url     : https://prove2.me/submissions/f0f9b81d-d0bf-413c-a374-d5be432d3c9f

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
import Definitions.hex_07.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacter
import Theorems.hex_df.hex_b2.Thm_GlobalTheory_CompanionTheory_CenTheta_RealCentral_sgR_norm
import Theorems.hex_4f.hex_2a.Thm_GlobalTheory_CompanionTheory_CenTheta_RealCentral_abs_mul_inv
import Theorems.hex_3a.hex_a6.Thm_GlobalTheory_CompanionTheory_PhiInfIso_phiIso
import Theorems.hex_32.hex_6a.Thm_GlobalTheory_CompanionTheory_RealWeil_rWR_m


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.CenTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CenTheta GlobalTheory.CompanionTheory.CenTheta.RealCentral
namespace GlobalTheory.CompanionTheory.CenTheta.RealCentral
theorem _root_.solution (n : ℤ) {a : ℝ} (ha : a ≠ 0) (m : ℝ) (z : ℂ) :
    rWR a⁻¹ 0 0 (a⁻¹)⁻¹ (fun y => PhiInf n (y * (((|a| * m : ℝ)) : ℂ))) z =
      (((a⁻¹ : ℝ) : ℂ) * sgR a ^ (-n)) * PhiInf n (z * (m : ℂ)) := by
  rw [GlobalTheory.CompanionTheory.RealWeil.rWR_m (inv_ne_zero ha)]
  have e : ((a⁻¹ : ℝ) : ℂ) * z * (((|a| * m : ℝ)) : ℂ) = z * (m : ℂ) * sgR a := by
    rw [← abs_mul_inv ha]; push_cast; ring
  rw [e, (GlobalTheory.CompanionTheory.PhiInfIso.phiIso n).2 _ _ (sgR_norm a)]
  ring
end GlobalTheory.CompanionTheory.CenTheta.RealCentral
