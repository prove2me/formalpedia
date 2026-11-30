-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.frame_unmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:15.056486+00:00
-- url     : https://prove2.me/submissions/124efde3-3515-4397-a801-478c2c3d7b16

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E E' : Type}
    [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E'] {f : E →ₗ[Ω] E'} (hf : Function.Injective f)
    {L : Lat ξ E} {r : ℕ} {b : Fin r → E} {q : Cpt ξ} (h : (L.map f).IsFrameAt (fun a => f (b a)) q) :
    L.IsFrameAt b q := by
  refine ⟨LinearIndependent.of_comp f h.1, ?_⟩
  have h2 := h.2
  refine Submodule.map_injective_of_injective (f := f.restrictScalars (regAt ξ q)) hf ?_
  refine h2.trans ?_
  rw [Submodule.map_span, ← Set.range_comp]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
