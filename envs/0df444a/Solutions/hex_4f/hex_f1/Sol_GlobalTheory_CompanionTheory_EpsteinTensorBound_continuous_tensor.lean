-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinTensorBound.continuous_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:38:12.574605+00:00
-- url     : https://prove2.me/submissions/a87a3534-d9c8-4ae2-bd4b-29692e76aeea

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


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
theorem _root_.solution (φ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) {g : (Fin 2 → Af) → ℂ}
    (hg : g ∈ finiteSchwartzBruhat2 ℚ) : Continuous (schwartzBruhatTensor2 φ g) := by
  have h1 : Continuous (Adele2.infPart (K := ℚ)) :=
    continuous_pi fun i ↦ (homeomorphMixedSpace ℚ).continuous.comp
      (continuous_fst.comp (continuous_apply i))
  have h2 : Continuous (Adele2.finPart (K := ℚ)) :=
    continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)
  exact (φ.continuous.comp h1).mul (hg.1.continuous.comp h2)
end GlobalTheory.CompanionTheory.EpsteinTensorBound
