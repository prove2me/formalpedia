-- Prove2me | solution 1 for LateralTheory.E.HalfDegreeVanishing.LeafHalf2_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:19.896144+00:00
-- url     : https://prove2.me/submissions/eb21e784-3561-406f-8f7e-ca742ba36ea4

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
import Theorems.hex_73.hex_89.Thm_LateralTheory_E_HalfDegreeVanishing_allSec_of
import Theorems.hex_f9.hex_68.Thm_LateralTheory_E_HalfDegreeVanishing_secondBlockUnimodularLocus_inclusion_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.HalfDegreeVanishing
namespace LateralTheory.E.HalfDegreeVanishing
theorem _root_.solution (hM : LeafMapW) : LeafHalf2 := by
  intro E a b V W
  obtain ⟨g, hg1, hg2⟩ := hM V W
  refine ⟨U2 V W, f2 V W, pullback.lift (f2 V W ≫ PB.pr _) g (by rw [hg1, Category.assoc]), secondBlockUnimodularLocus_inclusion_mono V W, ?_, ?_, ?_⟩
  · exact pullback.lift_fst _ _ _
  · rw [PB.line, ← Category.assoc, pullback.lift_snd, hg2]
  · intro n X x h
    exact ⟨⟨x, allSec_of V W x h⟩, rfl⟩
end LateralTheory.E.HalfDegreeVanishing
