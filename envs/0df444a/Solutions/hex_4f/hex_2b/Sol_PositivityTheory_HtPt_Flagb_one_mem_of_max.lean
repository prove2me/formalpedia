-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.one_mem_of_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:12.294982+00:00
-- url     : https://prove2.me/submissions/6c520586-8745-4a6d-a880-fa95cba67284

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {A Ω W : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup W] [Module Ω W] [Module A W]
  [IsScalarTower A Ω W]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution (I : Ideal A) (h : ∀ m : Ideal A, m.IsMaximal → ∃ s ∈ I, s ∉ m) : (1 : A) ∈ I := by
  by_contra h1
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I ((Ideal.ne_top_iff_one I).2 h1)
  obtain ⟨s, hs, hs'⟩ := h m hm
  exact hs' (hle hs)
end PositivityTheory.HtPt.Flagb
