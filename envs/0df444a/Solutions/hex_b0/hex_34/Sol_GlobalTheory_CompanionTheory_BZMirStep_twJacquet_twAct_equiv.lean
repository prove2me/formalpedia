-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirStep.twJacquet_twAct_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:01:41.299121+00:00
-- url     : https://prove2.me/submissions/c59b832d-920c-45f4-82f6-37f803b6d127

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CompanionTheory_BZMirStep_twKer_twAct_eq_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirStep
variable {G M V : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.BZMirStep
theorem _root_.solution (ρ : Representation ℂ G V) (N₁ : Subgroup G) (θ₁ : N₁ →* ℂˣ) (s : M →* G)
    (hs : ∀ (m : M) (n : N₁), ∃ h : s m * (n : G) * (s m)⁻¹ ∈ N₁, θ₁ ⟨_, h⟩ = θ₁ n)
    (N₂ : Subgroup M) (θ₂ : N₂ →* ℂˣ) (N : Subgroup G) (θ : N →* ℂˣ)
    (h1 : ∀ u : N₁, ∃ h : (u : G) ∈ N, θ ⟨u, h⟩ = θ₁ u)
    (h2 : ∀ a : N₂, ∃ h : s a ∈ N, θ ⟨s a, h⟩ = θ₂ a)
    (h3 : ∀ u : N, ∃ u₁ : N₁, ∃ a : N₂, (u : G) = u₁ * s a) :
    Nonempty (TwJacquet (twAct ρ N₁ θ₁ s hs) N₂ θ₂ ≃ₗ[ℂ] TwJacquet ρ N θ) := by
  obtain ⟨e, hle⟩ := twKer_twAct_eq_map ρ N₁ θ₁ s hs N₂ θ₂ N θ h1 h2 h3
  exact ⟨(Submodule.quotEquivOfEq _ _ e).trans (Submodule.quotientQuotientEquivQuotient _ _ hle)⟩
end GlobalTheory.CompanionTheory.BZMirStep
