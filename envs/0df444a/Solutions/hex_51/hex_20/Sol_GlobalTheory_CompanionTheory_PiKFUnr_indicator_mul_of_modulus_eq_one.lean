-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PiKFUnr.indicator_mul_of_modulus_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:12.637308+00:00
-- url     : https://prove2.me/submissions/494be77f-6acb-4093-b10a-f84efc80f07d

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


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
    [IsNonarchimedeanLocalField K] {t : K} (ht : modulus t = 1) (y : K) :
    Set.indicator {x : K | x ∈ 𝒪[K]} (1 : K → ℂ) (y * t) =
      Set.indicator {x : K | x ∈ 𝒪[K]} (1 : K → ℂ) y := by
  have h : y * t ∈ 𝒪[K] ↔ y ∈ 𝒪[K] := by
    rw [← modulus_le_one_iff, ← modulus_le_one_iff, modulus_mul, ht, mul_one]
  by_cases hy : y ∈ 𝒪[K]
  · rw [Set.indicator_of_mem (show y * t ∈ {x : K | x ∈ 𝒪[K]} from h.2 hy),
      Set.indicator_of_mem (show y ∈ {x : K | x ∈ 𝒪[K]} from hy)]
    rfl
  · rw [Set.indicator_of_notMem (show y * t ∉ {x : K | x ∈ 𝒪[K]} from fun h' => hy (h.1 h')),
      Set.indicator_of_notMem (show y ∉ {x : K | x ∈ 𝒪[K]} from hy)]
end GlobalTheory.CompanionTheory.PiKFUnr
