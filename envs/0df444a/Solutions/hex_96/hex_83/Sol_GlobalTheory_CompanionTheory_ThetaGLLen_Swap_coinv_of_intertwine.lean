-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaGLLen.Swap.coinv_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:05:06.365124+00:00
-- url     : https://prove2.me/submissions/fe6bed33-3fd2-4332-9e9a-718f268d6a45

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_49.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwap
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_SmGL_hasFiniteLength_comp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen GlobalTheory.CompanionTheory.ThetaGLLen.Swap
variable {Γ G V V' : Type} [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CompanionTheory.ThetaGLLen.Swap
theorem _root_.solution (τ : Representation ℂ (Γ × G) V) (τ' : Representation ℂ (Γ × G) V')
    (ψ ψ' : Γ →* ℂˣ) (T : V ≃ₗ[ℂ] V') (θ : Γ →* Γ) (θ' : G →* G)
    (hθ : Function.Surjective θ) (hθ' : Function.Surjective θ')
    (hT : ∀ γ g v, T (τ (γ, g) v) = τ' (θ γ, θ' g) (T v)) (hψ : ∀ γ, ψ' (θ γ) = ψ γ)
    (h : HasFiniteLength (coinv τ' ψ')) : HasFiniteLength (coinv τ ψ) := by
  have key : ∀ (γ : Γ) (v : V), T (τ (γ, 1) v - (ψ γ : ℂ) • v) =
      τ' (θ γ, 1) (T v) - (ψ' (θ γ) : ℂ) • T v := fun γ v => by
    rw [map_sub, map_smul, hT, map_one, hψ]
  have hrel : (twRel (τ.comp (MonoidHom.inl Γ G)) ψ).map (T : V →ₗ[ℂ] V') =
      twRel (τ'.comp (MonoidHom.inl Γ G)) ψ' := by
    unfold twRel
    rw [Submodule.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨_, ⟨γ, v, rfl⟩, rfl⟩
      exact ⟨θ γ, T v, key γ v⟩
    · rintro ⟨γ', v', rfl⟩
      obtain ⟨γ, rfl⟩ := hθ γ'
      refine ⟨_, ⟨γ, T.symm v', rfl⟩, ?_⟩
      have := key γ (T.symm v')
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
  let E : (coinv τ ψ).Equiv ((coinv τ' ψ').comp θ' : Representation ℂ G _) :=
    Representation.Equiv.mk (Submodule.Quotient.equiv _ _ T hrel) fun g =>
      Submodule.linearMap_qext _ (LinearMap.ext fun v => by
        show Submodule.Quotient.mk (T (τ (1, g) v)) = Submodule.Quotient.mk (τ' (1, θ' g) (T v))
        rw [hT, map_one])
  exact HasFiniteLength.of_equiv ((hasFiniteLength_comp_iff _ θ' hθ').2 h) E.symm
end GlobalTheory.CompanionTheory.ThetaGLLen.Swap
