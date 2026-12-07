-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJTwo.WhB.one_le_modulus_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:44:20.918692+00:00
-- url     : https://prove2.me/submissions/b8b9bf20-839e-4b26-ab50-1219f67aeb3b

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.WhB
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJTwo.WhB
theorem _root_.solution {c d e f : F} (hc : c ≠ 0) (he : e ∈ 𝒪[F]) (hf : f ∈ 𝒪[F])
    (hdc : modulus d ≤ modulus c) (h : c * e + d * f = 1) : 1 ≤ modulus c := by
  have hpos := modulus_pos hc
  have hq : d / c ∈ 𝒪[F] := by
    rw [← modulus_le_one_iff, div_eq_mul_inv, modulus_mul, modulus_inv]
    exact mul_inv_le_one_of_le₀ hdc (le_of_lt hpos)
  have hi : c⁻¹ = e + d / c * f := by
    field_simp
    linear_combination -h
  have hi' : c⁻¹ ∈ 𝒪[F] := by
    rw [hi]
    exact add_mem he (mul_mem hq hf)
  have := (modulus_le_one_iff).2 hi'
  rw [modulus_inv] at this
  exact (inv_le_one₀ hpos).1 this
end GlobalTheory.CompanionTheory.GJTwo.WhB
