-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.isCptGen_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:00:59.160168+00:00
-- url     : https://prove2.me/submissions/95386e26-75a6-4401-bf71-1306de5fd522

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_8e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_stalkMap_bijective
import Theorems.hex_c1.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_genMap_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {j : W ⟶ Y} [IsOpenImmersion j] {ζ : Spec (CommRingCat.of Ω) ⟶ W}
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution (hg : IsCptGen (ζ ≫ j)) : IsCptGen ζ := by
  refine ⟨?_, ?_⟩
  · have e : Scheme.stalkClosedPointTo (ζ ≫ j) = j.stalkMap _ ≫ Scheme.stalkClosedPointTo ζ :=
      Scheme.stalkClosedPointTo_comp ζ j
    have hb := hg.bij
    rw [e] at hb
    have hs := stalkMap_bijective (j := j) (ζ (IsLocalRing.closedPoint Ω))
    exact (Function.Bijective.of_comp_iff _ hs).1 hb
  · rintro ⟨w, h⟩ s t hst
    obtain ⟨s, rfl⟩ := (stalkMap_bijective (j := j) w).2 s
    obtain ⟨t, rfl⟩ := (stalkMap_bijective (j := j) w).2 t
    rw [genMap_open w h, genMap_open w h] at hst
    rw [hg.inj _ hst]
end GlobalTheory.CompanionTheory.Ar.CoordMap
