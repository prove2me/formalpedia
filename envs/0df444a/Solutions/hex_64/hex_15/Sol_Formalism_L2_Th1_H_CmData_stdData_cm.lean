-- Prove2me | solution 1 for Formalism.L2.Th1.H.CmData.stdData_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:00:23.571212+00:00
-- url     : https://prove2.me/submissions/cc382be3-34ae-4634-b7c0-58bb5f2247f6

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_f7.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlockFirstBlockEmb
import Definitions.hex_5c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_ScalePairMulMulEq
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Theorems.hex_79.hex_d3.Thm_Formalism_L2_Th1_H_CmData_isSelfDual_matH_blk4_pow4
import Theorems.hex_0c.hex_ae.Thm_Formalism_L2_Th1_H_CmData_selfDual_img
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b
import Theorems.hex_0b.hex_3f.Thm_Formalism_L2_Th1_H_CmStdCharScale_proof
import Theorems.hex_b1.hex_81.Thm_Formalism_L2_Th1_H_quadMultiplierRules
import Theorems.hex_ed.hex_7a.Thm_Formalism_L2_Th1_H_quadMultiplierSemicharacter
import Theorems.hex_b5.hex_37.Thm_Formalism_L2_Th1_H_standardFormBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.CmData
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.Th1.H.CmData
theorem _root_.solution (a : ℕ) (b c : ℤ) (d : ℕ) (ha : 0 < a) (hd : 0 < d) (lam : ℂ) (hlam : lam ≠ 0)
    (h4 : 4 * (a : ℤ) * c = b ^ 2 + d)
    (hodd : Odd a) (h8 : d % 8 = 7) (h : Matrix n n ℂ) (Λ : AddSubgroup (n → ℂ))
    (g : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ))
    (hg : IsIsom (matH (blk4 h)) (stdH (cmL a b d ha hd lam hlam) (Fin 4 × n))
      (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)))
    (hsd : IsSelfDual (matH h) Λ) (hst : ∀ x ∈ Λ, cmTheta b d • x ∈ Λ)
    (i1 : relIdx (stdLat (cmL a b d ha hd lam hlam) (Fin 4 × n))
      (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) ≠ 0)
    (i2 : relIdx (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ))
      (stdLat (cmL a b d ha hd lam hlam) (Fin 4 × n)) ≠ 0) :
    StdData (cmL a b d ha hd lam hlam) (lam * a) h Λ (alphaQ (Real.sqrt d / 2) (matH h))
      (alphaQ (Real.sqrt d / 2) (stdH (cmL a b d ha hd lam hlam) (Fin 4 × n))) g where
  per := (cmL a b d ha hd lam hlam).ω₁_mem_lattice
  half := (cmL a b d ha hd lam hlam).ω₁_div_two_notMem_lattice
  isom := hg
  alpha0 := by simp [alphaQ, qOf]
  betaStd := fun x hx => CmStdCharScale_proof a b c d ha hd lam hlam h4 hodd h8 _ x hx
  betaSemi := by
    have hsd' := selfDual_img _ _ g hg _ (isSelfDual_matH_blk4_pow4 h Λ hsd)
    refine (quadMultiplierSemicharacter _ _ (standardFormBasic _ _).2.1 b d (odd_b a b c d h4 h8) _ (le_of_eq hsd'.symm) ?_).2.2
    rintro x ⟨x', hx', rfl⟩
    refine ⟨cmTheta b d • x', fun a' => hst _ (hx' a'), ?_⟩
    simp
  betaAlpha := by
    intro x
    rw [← quadMultiplierRules.2 n h]
    exact quadMultiplierRules.1 _ _ _ _ _ hg _ x
  selfDual := selfDual_img _ _ g hg _ (isSelfDual_matH_blk4_pow4 h Λ hsd)
  idx₁ := i1
  idx₂ := i2
end Formalism.L2.Th1.H.CmData
