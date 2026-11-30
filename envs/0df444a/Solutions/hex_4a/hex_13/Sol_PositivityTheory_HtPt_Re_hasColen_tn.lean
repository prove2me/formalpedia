-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.hasColen_tn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:13.922118+00:00
-- url     : https://prove2.me/submissions/3498a4da-ff5c-47a2-8341-8478c7157f1a

import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix Kronecker
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace PositivityTheory.HtPt.Re
theorem _root_.solution {v : Valuation C NNReal} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {M : Submodule R (X → C)} {M' : Submodule R (Y → C)} {c c' : NNReal}
    (h : HasColen R v M c) (h' : HasColen R v M' c') :
    HasColen R v (tn M M') (c ^ Fintype.card Y * c' ^ Fintype.card X) := by
  obtain ⟨B, rfl, rfl⟩ := h
  obtain ⟨B', rfl, rfl⟩ := h'
  exact ⟨B ⊗ₖ B', tn_cols B B', by rw [Matrix.det_kronecker, map_mul, map_pow, map_pow]⟩
end PositivityTheory.HtPt.Re
