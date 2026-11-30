-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.exists_chart_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:13:38.742034+00:00
-- url     : https://prove2.me/submissions/b6f1d8e2-47b9-4f6d-9244-b10c1d202268

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution (q : Proj (grading o x)) :
    ∃ (c : κ) (hc : x c ≠ 0) (p : Spec (.of (Away (grading o x) (coord (o := o) (x := x) c)))),
      Proj.awayι (grading o x) (coord c) (coord_mem c) one_pos p = q := by
  have h1 := Proj.iSup_basicOpen_eq_top' (grading o x) (fun c => coord (o := o) (x := x) c)
    (fun c => ⟨1, coord_mem c⟩) adjoin_coord_eq_top
  have h2 : q ∈ (⊤ : (Proj (grading o x)).Opens) := trivial
  rw [← h1, TopologicalSpace.Opens.mem_iSup] at h2
  obtain ⟨c, hc⟩ := h2
  have hxc : x c ≠ 0 := by
    intro h0
    have h3 : coord (o := o) (x := x) c = 0 := by
      refine Subtype.ext ?_
      change Polynomial.monomial 1 (x c) = 0
      rw [h0, map_zero]
    rw [h3, Proj.basicOpen_zero] at hc
    exact hc
  rw [← Proj.opensRange_awayι (grading o x) _ (coord_mem c) one_pos] at hc
  obtain ⟨p, hp⟩ := hc
  exact ⟨c, hxc, p, hp⟩
end GlobalTheory.CompanionTheory.Ar.ClSch
