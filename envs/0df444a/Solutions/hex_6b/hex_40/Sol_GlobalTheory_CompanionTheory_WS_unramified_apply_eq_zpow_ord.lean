-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.unramified_apply_eq_zpow_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:44.825414+00:00
-- url     : https://prove2.me/submissions/2d0ac4e9-bc5c-4adf-b468-cc26d17e2bfe

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterAnnulusIntegral
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_e0.hex_86.Thm_GroundTheory_LocalField_isUnramifiedChar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS
namespace GlobalTheory.CompanionTheory.WS
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {μ : Fˣ →* ℂˣ} (hμ : IsUnramifiedChar μ) (u : Fˣ) :
    ((μ u : ℂˣ) : ℂ) = ((μ (unifUnit F) : ℂˣ) : ℂ) ^ ord (u : F) := by
  have h0 : (unifUnit F ^ (-ord (u : F)) * u) ∈ ordShell F 0 := by
    rw [mem_ordShell, ord_units_mul, ord_unifUnit_zpow]
    omega
  have h1 : μ (unifUnit F ^ (-ord (u : F)) * u) = 1 := isUnramifiedChar_iff.mp hμ _ h0
  have h2 : μ u = μ (unifUnit F) ^ ord (u : F) := by
    rw [map_mul, map_zpow, _root_.zpow_neg] at h1
    exact (inv_mul_eq_one.mp h1).symm
  rw [h2, Units.val_zpow_eq_zpow_val]
end GlobalTheory.CompanionTheory.WS
