-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConvMat.Phi_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:53.061508+00:00
-- url     : https://prove2.me/submissions/a5c72020-c751-48a0-a549-416125e4578d

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_03.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfIsOpen
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTerm
import Definitions.hex_9b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermConvolutionHecke
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConvMat
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
namespace GlobalTheory.CompanionTheory.ConvMat
theorem _root_.solution {w : Pl E} (f₁ f₂ : GLw n w → ℂ) (x y z B c : GLw n w)
    (hne : Phi f₁ f₂ x z B (c * y) ≠ 0) :
    B ∈ ({x} : Set (GLw n w)) * (tsupport f₁ * tsupport f₂) * {z⁻¹} ∧
      c ∈ ({x} : Set (GLw n w)) * tsupport f₁ * {y⁻¹} := by
  have h₁ := subset_tsupport _ (left_ne_zero_of_mul hne)
  have h₂ := subset_tsupport _ (right_ne_zero_of_mul hne)
  constructor
  · have e : B = x * ((x⁻¹ * (c * y)) * ((c * y)⁻¹ * B * z)) * z⁻¹ := by group
    rw [e]
    exact Set.mul_mem_mul (Set.mul_mem_mul rfl (Set.mul_mem_mul h₁ h₂)) rfl
  · have e : c = x * (x⁻¹ * (c * y)) * y⁻¹ := by group
    rw [e]
    exact Set.mul_mem_mul (Set.mul_mem_mul rfl h₁) rfl
end GlobalTheory.CompanionTheory.ConvMat
