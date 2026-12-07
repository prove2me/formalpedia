-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.det_inverse_twist_mem_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:01.288024+00:00
-- url     : https://prove2.me/submissions/29c78652-0303-4498-801f-94dbfae5357e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
import Theorems.hex_98.hex_37.Thm_GlobalTheory_CompanionTheory_RS_det_rationalEmbedding
import Theorems.hex_63.hex_51.Thm_GlobalTheory_CompanionTheory_RS_scalar_diagonal_of_rational
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution {g : G2} (hg : g ∈ Gam) : inv2 g ∈ Gam := by
  obtain ⟨γ, rfl⟩ := hg
  have h1 : inv2 (AdelicGLn.diagonal ℚ 2 γ) =
      dia2 (dg2 (GeneralLinearGroup.det γ)⁻¹ (GeneralLinearGroup.det γ)⁻¹ * γ) := by
    change dg2 (GeneralLinearGroup.det (dia2 γ))⁻¹ (GeneralLinearGroup.det (dia2 γ))⁻¹ * dia2 γ =
      AdelicGLn.diagonal ℚ 2 (dg2 (GeneralLinearGroup.det γ)⁻¹ (GeneralLinearGroup.det γ)⁻¹ * γ)
    rw [det_rationalEmbedding, ← map_inv, scalar_diagonal_of_rational, map_mul]
  exact ⟨_, h1.symm⟩
end GlobalTheory.CompanionTheory.RS
