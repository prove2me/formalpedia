-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.Tri.ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:36:39.376244+00:00
-- url     : https://prove2.me/submissions/3885175c-fc99-4de7-867f-07fd70f4390b

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf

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
theorem _root_.solution {n : ℤ} {a : Cocycle A I n} {c : Cochain B I n} {b : Cocycle D I (n + 1)} (h : Tri i l r a c b) :
    CohomologyClass.mk b ∈ (hpb r I (n + 1)).ker := by
  rw [AddMonoidHom.mem_ker, hpb, cpre_mk, CohomologyClass.mk_eq_zero_iff]
  have : zcomp (Cocycle.ofHom r) b (zero_add (n + 1)) = 0 := Cocycle.ext (by
    change pb r b.1 = _
    rw [h.2.2, Cocycle.coe_zero])
  rw [this]
  exact zero_mem _
end Tri
end LateralTheory.CohomologicalPurity.Bd
