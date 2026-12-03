-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Abs.toA_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:41:05.588971+00:00
-- url     : https://prove2.me/submissions/81ee13c6-8a7c-4ff6-bdac-bfecaedf7110

import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

open MvPowerSeries UpperTheory.V.Alg
open UpperTheory.V.UnitaryThreeInertia.Abs

theorem solution {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (W : WPres O ℤ R) : Function.Surjective (toA W) := by
  intro y
  have hlift : ∃ f : FA O W.wt, W.π (ser f) = (y : R) := by
    refine Submodule.iSup_induction W.part
      (motive := fun r => ∃ f : FA O W.wt, W.π (ser f) = r) y.property
      (fun j r hr => ?_) ?_ (fun r s hr hs => ?_)
    · rcases hr with ⟨f, hf, rfl⟩
      exact ⟨mkF f hf, rfl⟩
    · exact ⟨0, map_zero W.π⟩
    · rcases hr with ⟨f, hf⟩
      rcases hs with ⟨g, hg⟩
      refine ⟨f + g, ?_⟩
      change W.π (ser f + ser g) = r + s
      rw [map_add, hf, hg]
  obtain ⟨f, hf⟩ := hlift
  exact ⟨f, Subtype.ext hf⟩
