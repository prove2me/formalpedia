-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaussLam.Right.mem_valBall_of_modulus_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:27.553349+00:00
-- url     : https://prove2.me/submissions/3bcaf8c0-0764-4701-8ada-d77b2270f2f0

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_23.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOne
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero
import Theorems.hex_61.hex_d1.Thm_GroundTheory_LocalField_one_lt_residueCard_nnreal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
open Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Right
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
omit [ValuativeRel E]
namespace GlobalTheory.CompanionTheory.GaussLam.Right
theorem _root_.solution {d : F} {n : ℤ} (h : modulus d < (residueCard F : ℝ≥0) ^ (-n)) :
    d ∈ valBall F n := by
  by_cases h0 : d = 0
  · subst h0; exact zero_mem _
  rw [mem_valBall_iff_le_ord h0]
  rw [modulus_of_ne_zero h0] at h
  have := (zpow_lt_zpow_iff_right₀ one_lt_residueCard_nnreal).1 h
  omega
end GlobalTheory.CompanionTheory.GaussLam.Right
