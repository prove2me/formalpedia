-- Prove2me | solution 1 for Formalism.IndefR.Bridge.adForms_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:21:39.263413+00:00
-- url     : https://prove2.me/submissions/39013da4-257d-4795-9dd4-5cb36cc1fe72

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable {I : Type} [Fintype I] {y : I → G}
namespace Formalism.IndefR.Bridge
theorem _root_.solution (hy : IsReps ι J y) {F F' : G → W} (hF : F ∈ AdForms ι ρ J χ)
    (hF' : F' ∈ AdForms ι ρ J χ) (h : ∀ i, F (y i) = F' (y i)) : F = F' := by
  have hm : ∀ (γ : Γ) (h : G) (k : J), F (ι γ * h * k) = (χ k : ℂ) • ρ γ (F h) := hF
  have hm' : ∀ (γ : Γ) (h : G) (k : J), F' (ι γ * h * k) = (χ k : ℂ) • ρ γ (F' h) := hF'
  funext x
  obtain ⟨i, ⟨γ, k, rfl⟩, -⟩ := hy x
  rw [hm, hm', h i]
end Formalism.IndefR.Bridge
