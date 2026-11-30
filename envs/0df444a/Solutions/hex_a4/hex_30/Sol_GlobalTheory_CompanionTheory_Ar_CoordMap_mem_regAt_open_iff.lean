-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.mem_regAt_open_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:03:43.765807+00:00
-- url     : https://prove2.me/submissions/b33bf7c2-5cfc-4317-88b5-d434c4f9a685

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
theorem _root_.solution (w : W) (h : genPt ζ ⤳ w) (a : Ω) :
    a ∈ regAt ζ ⟨w, h⟩ ↔ a ∈ regAt (ζ ≫ j) ⟨j w, specializes_comp_iff.2 h⟩ := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := (stalkMap_bijective (j := j) w).2 s
    exact ⟨t, (genMap_open w h t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, genMap_open w h t⟩
end GlobalTheory.CompanionTheory.Ar.CoordMap
