-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_half_le_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:34.803032+00:00
-- url     : https://prove2.me/submissions/c499058c-b65e-41d7-b933-935efc8f8bae

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
import Theorems.hex_3a.hex_02.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_abs_realEquiv
import Theorems.hex_ec.hex_a1.Thm_GroundTheory_Automorphic_GL2Classical_realPart_orthogonal
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup
namespace GlobalTheory.CompanionTheory.EpsteinTensorBound
theorem _root_.solution {κ : G2} (hκ : κ ∈ (maxCompact : Subgroup G2)) :
    ∃ j : Fin 2, 1 / 2 ≤ ‖((κ : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 j).1 default‖ := by
  have h := (GroundTheory.Automorphic.GL2Classical.realPart_orthogonal hκ).2.1
  have hE : ∀ j : Fin 2, ‖((κ : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 j).1 default‖ =
      |(realPart κ : Matrix (Fin 2) (Fin 2) ℝ) 1 j| := fun j ↦
    (abs_realEquiv _).symm
  by_contra hc
  push Not at hc
  have h0 := hc 0
  have h1 := hc 1
  rw [hE] at h0 h1
  have a0 := abs_lt.1 h0
  have a1 := abs_lt.1 h1
  nlinarith
end GlobalTheory.CompanionTheory.EpsteinTensorBound
