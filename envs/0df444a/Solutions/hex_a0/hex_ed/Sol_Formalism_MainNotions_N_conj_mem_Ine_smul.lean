-- Prove2me | solution 1 for Formalism.MainNotions.N.conj_mem_Ine_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:39:06.818454+00:00
-- url     : https://prove2.me/submissions/454687a3-a4aa-410e-ad56-75433900470e

import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
open scoped Pointwise
namespace Formalism.MainNotions.N
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (A : ValuationSubring Ω) (τ σ : G F Ω) (hσ : σ ∈ Ine (F := F) A) :
    τ * σ * τ⁻¹ ∈ Ine (F := F) (τ • A) := by
  have hmem : ∀ x : Ω, x ∈ τ • A ↔ (τ⁻¹ : G F Ω) x ∈ A := by
    intro x
    rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := τ⁻¹), inv_smul_smul]
    rfl
  have hlt : ∀ y : Ω, (τ • A).valuation y < 1 ↔ A.valuation ((τ⁻¹ : G F Ω) y) < 1 := by
    intro y
    rw [valuation_lt_one_iff', valuation_lt_one_iff', hmem, hmem, map_inv₀,
      map_eq_zero_iff _ (τ⁻¹ : G F Ω).injective]
  refine ⟨?_, fun x hx => ?_⟩
  · show (τ * σ * τ⁻¹) • (τ • A) = τ • A
    rw [mul_smul, mul_smul, inv_smul_smul]
    congr 1
    exact hσ.1
  · rw [hlt]
    have hx' : A.valuation ((τ⁻¹ : G F Ω) x) ≤ 1 := by
      rw [A.valuation_le_one_iff, ← hmem]
      exact ((τ • A).valuation_le_one_iff x).mp hx
    have e : (τ⁻¹ : G F Ω) ((τ * σ * τ⁻¹) x - x) = σ ((τ⁻¹ : G F Ω) x) - (τ⁻¹ : G F Ω) x := by
      rw [map_sub]
      congr 1
      show (τ⁻¹ * (τ * σ * τ⁻¹)) x = _
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
      rfl
    rw [e]
    exact hσ.2 _ hx'
end Formalism.MainNotions.N
