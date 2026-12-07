-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GLFinVol.ball_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:33:21.955488+00:00
-- url     : https://prove2.me/submissions/b5873b3d-bace-4824-a67e-e53e313f76cd

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Definitions.hex_80.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnModulusPowBall
import Definitions.hex_22.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedRegionDetPowLtTop
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLFinVol
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GLFinVol
theorem _root_.solution (μ : Measure F) [μ.IsAddHaarMeasure] (c : ℝ) :
    μ {x : F | (modulus x : ℝ) ≤ c} < ⊤ := by
  have hq1 : (1 : ℝ) < (residueCard F : ℝ) := by exact_mod_cast one_lt_residueCard (K := F)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c hq1
  refine lt_of_le_of_lt (measure_mono ?_) (isCompact_valBall (K := F) (-(n : ℤ))).measure_lt_top
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]
    exact zero_mem _
  have hmod : (modulus x : ℝ) = (residueCard F : ℝ) ^ (-ord x) := by
    rw [modulus_of_ne_zero h0]
    push_cast
    rfl
  have h1 : (residueCard F : ℝ) ^ (-ord x) < (residueCard F : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast, ← hmod]
    exact lt_of_le_of_lt hx hn
  have h2 := (zpow_lt_zpow_iff_right₀ hq1).1 h1
  rw [SetLike.mem_coe, mem_valBall_iff_le_ord h0]
  omega
end GlobalTheory.CompanionTheory.GLFinVol
