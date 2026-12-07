-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.le_of_mul_pow_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:37:48.326199+00:00
-- url     : https://prove2.me/submissions/3724243a-d9f5-4fd3-9df7-ee01461d164a

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_58.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowRepsDistinctCosets
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Automorphic_Spherical_bdd_of_mem
import Theorems.hex_0d.hex_6f.Thm_GroundTheory_Automorphic_Spherical_bdd_zpow
import Theorems.hex_e7.hex_e6.Thm_GroundTheory_Automorphic_Spherical_le_of_bdd_zpow
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution {m n : ℕ} {y : F} (hy : y ∈ 𝒪[F])
    (h : y * (GLnLocal.uniformizer F : F) ^ n = (GLnLocal.uniformizer F : F) ^ m) : n ≤ m := by
  have hb := (bdd_of_mem hy).mul (bdd_zpow (F := F) (n : ℤ))
  rw [zero_add, zpow_natCast, h, ← zpow_natCast] at hb
  exact_mod_cast le_of_bdd_zpow hb
end GlobalTheory.CompanionTheory.LFUDom
