-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.HalfWt.norm_factor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:58.759925+00:00
-- url     : https://prove2.me/submissions/b2f8539b-88df-4417-9195-1b53deb7d2ab

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
import Theorems.hex_f5.hex_aa.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_param_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree GlobalTheory.CompanionTheory.EulerThree.HalfWt
open GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree.HalfWt
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {a s : ℂ} (ha : ‖a‖ = 1) (hs : 1 / 4 ≤ s.re) :
    ‖(1 - a * (p : ℂ) ^ (-s))⁻¹‖ ≤ (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have ht1 : (p : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hx : ‖a * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [norm_param_mul hp ha]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hlow : 1 - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ‖1 - a * (p : ℂ) ^ (-s)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a * (p : ℂ) ^ (-s))
    rw [norm_one] at this
    linarith
  rw [norm_inv]
  exact inv_anti₀ (by linarith) hlow
end GlobalTheory.CompanionTheory.EulerThree.HalfWt
