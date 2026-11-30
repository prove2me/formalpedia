-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TfLoc.Descent.exists_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:18:41.651932+00:00
-- url     : https://prove2.me/submissions/d21b7ac1-7abc-4baa-9c85-e6b2bdbcfdee

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
namespace GlobalTheory.CompanionTheory.TfLoc.Descent
theorem _root_.solution [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E)
    (hσ : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) (z : E) (hz : σ z = z) :
    ∃ a : k, algebraMap k E a = z := by
  have h : z ∈ (⊥ : IntermediateField k E) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro τ
    obtain ⟨m, rfl⟩ := (mem_powers_iff_mem_zpowers).2 (hσ τ)
    induction m with
    | zero => simp
    | succ m ih =>
      show (σ ^ (m + 1)) z = z
      have ih' : (σ ^ m) z = z := ih
      rw [pow_succ, AlgEquiv.mul_apply, hz, ih']
  exact IntermediateField.mem_bot.1 h
end GlobalTheory.CompanionTheory.TfLoc.Descent
