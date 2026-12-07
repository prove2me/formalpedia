-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ShimStep.measurableSet_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:07.131396+00:00
-- url     : https://prove2.me/submissions/72c6a944-b4bb-4cee-93d7-21b6ec029238

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep
namespace GlobalTheory.CompanionTheory.ShimStep
theorem _root_.solution (σ : SL(2, ℤ)) : MeasurableSet {z : ℍ | σ⁻¹ • z ∈ 𝒟} := by
  have hc : Continuous fun z : ℍ => σ⁻¹ • z := by
    have : (fun z : ℍ => σ⁻¹ • z) = fun z : ℍ => (((σ⁻¹ : SL(2, ℤ)) : SL(2, ℝ)) : GL (Fin 2) ℝ) • z := rfl
    rw [this]
    exact continuous_const_smul _
  have hcl : IsClosed 𝒟 := by
    have h1 : IsClosed {z : ℍ | 1 ≤ normSq (z : ℂ)} :=
      isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
    have h2 : IsClosed {z : ℍ | |z.re| ≤ 1 / 2} :=
      isClosed_le (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const
    exact h1.inter h2
  exact (hcl.preimage hc).measurableSet
end GlobalTheory.CompanionTheory.ShimStep
