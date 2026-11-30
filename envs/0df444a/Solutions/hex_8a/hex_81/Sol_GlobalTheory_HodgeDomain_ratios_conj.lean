-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.ratios_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:03.716208+00:00
-- url     : https://prove2.me/submissions/ed0f3d81-ab4d-463f-8a7c-13c5e01631c9

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
import Theorems.hex_14.hex_a2.Thm_GlobalTheory_HodgeDomain_nsq_conj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι n : Type} [Fintype ι] [Fintype n]
variable {h h0 : ι → Matrix n n ℂ}
namespace GlobalTheory.HodgeDomain
theorem _root_.solution [DecidableEq n] (h h0 T : ι → Matrix n n ℂ) (hT : ∀ τ, IsUnit (T τ).det) :
    ratios (fun τ => (T τ)ᴴ * h τ * T τ) (fun τ => (T τ)ᴴ * h0 τ * T τ) = ratios h h0 := by
  have inj : ∀ v : ι → n → ℂ, (fun τ => T τ *ᵥ v τ) = 0 → v = 0 := by
    intro v hv
    funext τ
    show v τ = 0
    have h1 : T τ *ᵥ v τ = 0 := congrFun hv τ
    calc v τ = (T τ)⁻¹ *ᵥ (T τ *ᵥ v τ) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hT τ), Matrix.one_mulVec]
      _ = 0 := by rw [h1, Matrix.mulVec_zero]
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun τ => T τ *ᵥ v τ, fun h' => hv (inj v h'), by rw [nsq_conj, nsq_conj]⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun τ => (T τ)⁻¹ *ᵥ w τ, ?_, ?_⟩
    · intro h'
      apply hw
      funext τ
      show w τ = 0
      have h1 : (T τ)⁻¹ *ᵥ w τ = 0 := congrFun h' τ
      calc w τ = T τ *ᵥ ((T τ)⁻¹ *ᵥ w τ) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hT τ), Matrix.one_mulVec]
        _ = 0 := by rw [h1, Matrix.mulVec_zero]
    · have e : (fun τ => T τ *ᵥ (fun τ => (T τ)⁻¹ *ᵥ w τ) τ) = w := by
        funext τ
        show T τ *ᵥ ((T τ)⁻¹ *ᵥ w τ) = w τ
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hT τ), Matrix.one_mulVec]
      rw [nsq_conj, nsq_conj, e]
end GlobalTheory.HodgeDomain
