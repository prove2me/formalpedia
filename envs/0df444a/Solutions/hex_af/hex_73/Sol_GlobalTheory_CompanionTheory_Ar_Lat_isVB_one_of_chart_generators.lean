-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lat.isVB_one_of_chart_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:01.280584+00:00
-- url     : https://prove2.me/submissions/5b1c8e03-2059-477c-809c-74751d2c917d

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.Lat
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Lat
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
    (h : CoordTie o ξ x) {L : Lat ξ E} {g : κ → E} {V : Submodule Ω E}
    (hL : ∀ (p : Cpt ξ) (c : κ), InChart ξ x c p → L p = Submodule.span (regAt ξ p) {g c})
    (h0 : ∀ c, x c ≠ 0 → g c ≠ 0) (hV : ∀ c, x c ≠ 0 → Submodule.span Ω {g c} = V) : L.IsVB 1 V := by
  intro p _
  obtain ⟨c, hc⟩ := h.cover p
  obtain ⟨U, -, hU⟩ := h.affine c hc.1
  refine ⟨U, (hU p.1).2 ⟨p.2, hc⟩, fun _ => g c, ?_, fun q _ hq => ⟨?_, ?_⟩⟩
  · rw [Set.range_const, hV c hc.1]
  · exact LinearIndependent.of_subsingleton 0 (h0 c hc.1)
  · obtain ⟨hs, hq'⟩ := (hU q.1).1 hq
    rw [hL q c hq', Set.range_const]
end GlobalTheory.CompanionTheory.Ar.Lat
