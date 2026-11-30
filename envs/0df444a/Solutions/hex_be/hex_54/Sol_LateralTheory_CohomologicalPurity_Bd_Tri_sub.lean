-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.Tri.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:26.95037+00:00
-- url     : https://prove2.me/submissions/89c7ceb2-0ac2-48aa-99e3-7930bb719973

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
import Theorems.hex_2e.hex_93.Thm_LateralTheory_CohomologicalPurity_Bd_pb_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R} {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd
namespace Tri
theorem _root_.solution {n : ℤ} {a a' : Cocycle A I n} {c c' : Cochain B I n} {b b' : Cocycle D I (n + 1)}
    (h : Tri i l r a c b) (h' : Tri i l r a' c' b') : Tri i l r (a - a') (c - c') (b - b') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · rw [pb_sub, h1, h1', Cocycle.coe_sub]
  · rw [Cocycle.coe_sub, pb_sub, h2, h2', δ_sub]
  · rw [Cocycle.coe_sub, pb_sub, h3, h3', sub_zero]
end Tri
end LateralTheory.CohomologicalPurity.Bd
