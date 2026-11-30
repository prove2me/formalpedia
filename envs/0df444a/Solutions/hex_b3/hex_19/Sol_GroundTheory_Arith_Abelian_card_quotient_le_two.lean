-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_quotient_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:20.672964+00:00
-- url     : https://prove2.me/submissions/959eec3e-cb6a-4f8b-bf15-a7720b7911c8

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_00.hex_71.Thm_GroundTheory_Arith_Abelian_card_quotient_le_of_rel
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hno : ∀ P Q R, P ∉ H → Q ∉ H → R ∉ H → P + Q + R ≠ 0) :
    Finite (G ⧸ H) ∧ Nat.card (G ⧸ H) ≤ 2 := by
  have := card_quotient_le_of_rel H ({()} : Finset Unit) (fun _ _ => True)
    (fun _ _ => ⟨(), Finset.mem_singleton_self _, trivial⟩)
    (fun P Q _ hP hQ _ _ => by
      by_contra hPQ
      have hQ' : -Q ∉ H := fun h => hQ (by simpa using H.neg_mem h)
      have hR : Q - P ∉ H := fun h => hPQ (by simpa using H.neg_mem h)
      exact hno P (-Q) (Q - P) hP hQ' hR (by abel))
  simpa using this
end GroundTheory.Arith.Abelian
