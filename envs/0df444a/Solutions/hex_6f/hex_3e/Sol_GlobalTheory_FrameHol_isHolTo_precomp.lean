-- Prove2me | solution 1 for GlobalTheory.FrameHol.isHolTo_precomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:13:29.38477+00:00
-- url     : https://prove2.me/submissions/65bea7c8-6f0a-4c1e-8c43-21d3e1c87b29

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_5e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermFormConjDiag
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_9c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsHolToPrecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FrameHol
namespace GlobalTheory.FrameHol
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {X : Scheme.{0}} {B : Set V} {y : V → (Sp ℂ ⟶ X)} (h : IsHolTo B y) {C : Set W}
    (hC : IsOpen C) {β : W → V} (hβ : DifferentiableOn ℂ β C) (hm : Set.MapsTo β C B) :
    IsHolTo C (fun w => y (β w)) := by
  unfold IsHolTo at h ⊢
  intro U f
  obtain ⟨hO, hD⟩ := h U f
  beta_reduce
  have hset : {w | w ∈ C ∧ ⊤ ≤ y (β w) ⁻¹ᵁ U} = C ∩ β ⁻¹' {b | b ∈ B ∧ ⊤ ≤ y b ⁻¹ᵁ U} := by
    ext w
    constructor
    · rintro ⟨hw, hU⟩
      exact ⟨hw, hm hw, hU⟩
    · rintro ⟨hw, -, hU⟩
      exact ⟨hw, hU⟩
  rw [hset]
  exact ⟨hβ.continuousOn.isOpen_inter_preimage hC hO,
    hD.comp (hβ.mono Set.inter_subset_left) (fun w hw => hw.2)⟩
end GlobalTheory.FrameHol
