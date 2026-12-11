-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSecPf.fam_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:49:36.291777+00:00
-- url     : https://prove2.me/submissions/28973489-07ef-4802-8068-2fa41797d488

import Mathlib
import Definitions.hex_10.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFamilyHeightBoundStatement
import Definitions.hex_ca.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightRightTranslateCompactBoundStatement
import Definitions.hex_00.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeightMajorantIntegrableStatement
import Definitions.hex_d3.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPowerIntegrableWeylOrbitStatement
import Definitions.hex_7c.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnDifferentiableOnIntegralStatement
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterContinuousUnitStatement
import Definitions.hex_f4.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftCommutesLeviEmbeddingStatement
import Definitions.hex_29.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientLeviEquivarianceStatement
import Definitions.hex_b8.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftUnipotentLeviCommutatorStatement
import Definitions.hex_64.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvarianceStatement
import Definitions.hex_93.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterQuadraticTraceStatement
import Definitions.hex_e7.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviFactorStatement
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_5b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulRight
import Definitions.hex_92.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSectionOfHeights
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSecPf
variable {D : D7} {n ρ p : ℕ}
namespace GlobalTheory.CompanionTheory.RSecPf
theorem _root_.solution {H : G D n → ℝ≥0} (hH : IsHt H) {φ : G D n → ℂ} {s₁ : ℂ} {B κ τ₂ : ℝ} (hB : 0 ≤ B) (hκ : 1 ≤ κ)
    (hf : ∀ (z : ℂ) (g : G D n), ‖fam H φ s₁ z g‖ ≤ B * (H g : ℝ) ^ (z.re + (n : ℝ) / 2))
    {z : ℂ} (h0 : 0 ≤ z.re + (n : ℝ) / 2) (h2 : z.re + (n : ℝ) / 2 ≤ τ₂) {x c : G D n}
    (hc : (H (x * c) : ℝ) ≤ κ * (H x : ℝ)) :
    ‖fam H φ s₁ z (x * c)‖ ≤ B * κ ^ τ₂ * (H x : ℝ) ^ (z.re + (n : ℝ) / 2) := by
  have hx : (0 : ℝ) < H x := NNReal.coe_pos.2 (hH.2.1 x)
  have hxc : (0 : ℝ) ≤ H (x * c) := NNReal.coe_nonneg _
  have hκ0 : 0 ≤ κ := by linarith
  calc ‖fam H φ s₁ z (x * c)‖ ≤ B * (H (x * c) : ℝ) ^ (z.re + (n : ℝ) / 2) := hf z _
    _ ≤ B * (κ * (H x : ℝ)) ^ (z.re + (n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxc hc h0) hB
    _ = B * κ ^ (z.re + (n : ℝ) / 2) * (H x : ℝ) ^ (z.re + (n : ℝ) / 2) := by
        rw [Real.mul_rpow hκ0 hx.le]; ring
    _ ≤ B * κ ^ τ₂ * (H x : ℝ) ^ (z.re + (n : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB) (Real.rpow_nonneg hx.le _)
        exact Real.rpow_le_rpow_of_exponent_le hκ h2
end GlobalTheory.CompanionTheory.RSecPf
