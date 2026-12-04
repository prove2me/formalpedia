-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone.IsPolarisation.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:28:24.13293+00:00
-- url     : https://prove2.me/submissions/574b89fe-3635-4cfe-af96-30e128a93943

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_NormalisedBlowupCone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone
namespace IsPolarisation
theorem _root_.solution {q : ℕ} {ψ : ConeFn H} (h : IsPolarisation q ψ) {X : Type} [AddCommGroup X]
    [Module (𝓞 E) X] (hX : IsCuspLattice E q X) {β : PosForm H X} (e : β.1 = 0) : ψ X β = 0 := by
  obtain ⟨-, ℓ, h1, -⟩ := h.1 X hX β
  rw [e, map_zero] at h1
  omega
end IsPolarisation
end GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone
