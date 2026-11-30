-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.IsLoc.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:56:10.749921+00:00
-- url     : https://prove2.me/submissions/377186a5-d972-4274-beca-fd2d3d9ddc8e

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
namespace GlobalTheory.Cris.SmallDescent
namespace IsLoc
theorem _root_.solution {T L S : Thick κ s} {ι : T ⟶ L} {x : T.B} (h : IsLoc ι x) {ψ ψ' : L ⟶ S}
    (e : ι ≫ ψ = ι ≫ ψ') : ψ = ψ' := by
  have e' : ∀ b, ψ.φ (ι.φ b) = ψ'.φ (ι.φ b) := fun b ↦ congrArg (fun u : T ⟶ S ↦ u.φ b) e
  refine Thick.hom_ext fun c ↦ ?_
  obtain ⟨n, N, hc⟩ := h.2.1 c
  refine ((h.1.map ψ.φ).pow N).mul_right_cancel ?_
  rw [← map_pow, ← map_mul, hc, ← map_pow, e', e', ← map_mul, map_pow, hc]
end IsLoc
end GlobalTheory.Cris.SmallDescent
