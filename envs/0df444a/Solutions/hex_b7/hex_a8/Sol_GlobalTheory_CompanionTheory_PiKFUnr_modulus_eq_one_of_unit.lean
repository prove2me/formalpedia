-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PiKFUnr.modulus_eq_one_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:23.873431+00:00
-- url     : https://prove2.me/submissions/7ee8bc44-901e-4323-a2f6-9594aeddfc07

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiKFUnr
namespace GlobalTheory.CompanionTheory.PiKFUnr
theorem _root_.solution {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (u : Kˣ) (h1 : (u : K) ∈ 𝒪[K]) (h2 : ((u⁻¹ : Kˣ) : K) ∈ 𝒪[K]) :
    modulus (u : K) = 1 := by
  refine le_antisymm (modulus_le_one_iff.2 h1) ?_
  have h := modulus_le_one_iff.2 h2
  rw [Units.val_inv_eq_inv_val, modulus_inv] at h
  exact (inv_le_one₀ (modulus_pos u.ne_zero)).1 h
end GlobalTheory.CompanionTheory.PiKFUnr
