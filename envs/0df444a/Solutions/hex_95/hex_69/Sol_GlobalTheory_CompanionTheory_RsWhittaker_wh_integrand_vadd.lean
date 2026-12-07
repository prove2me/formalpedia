-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RsWhittaker.wh_integrand_vadd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:03.736374+00:00
-- url     : https://prove2.me/submissions/b4fc6bf9-d411-4633-923b-bf8da079d168

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
import Theorems.hex_ea.hex_4c.Thm_GlobalTheory_CompanionTheory_RsWhittaker_unipotent_add
import Theorems.hex_dc.hex_15.Thm_GlobalTheory_CompanionTheory_RsWhittaker_unipotent_rational_eq_diagonal
import Theorems.hex_be.hex_4b.Thm_GroundTheory_Global_adelicChar_algebraMap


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
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GlobalTheory.CompanionTheory.RsWhittaker
theorem _root_.solution {φ : G2 → ℂ} (hφ : LInv φ) (g : G2)
    (ξ : AdeleRing.principalSubgroup (𝓞 ℚ) ℚ) (x : 𝔸[ℚ]) :
    φ (uni2 (ξ +ᵥ x) * g) * (adelicChar ℚ (-(ξ +ᵥ x)) : ℂ) = φ (uni2 x * g) * (adelicChar ℚ (-x) : ℂ) := by
  obtain ⟨_, q, rfl⟩ := ξ
  change φ (uni2 (algebraMap ℚ 𝔸[ℚ] q + x) * g) * (adelicChar ℚ (-(algebraMap ℚ 𝔸[ℚ] q + x)) : ℂ) = _
  rw [unipotent_add, unipotent_rational_eq_diagonal, mul_assoc, hφ, neg_add, AddChar.map_add_eq_mul, ← map_neg,
    adelicChar_algebraMap, one_mul]
end GlobalTheory.CompanionTheory.RsWhittaker
