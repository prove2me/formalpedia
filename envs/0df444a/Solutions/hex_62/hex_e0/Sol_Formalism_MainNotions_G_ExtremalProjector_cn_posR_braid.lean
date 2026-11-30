-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.cn_posR_braid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:34:39.772631+00:00
-- url     : https://prove2.me/submissions/79b24bc2-58b4-4402-b6cc-cde447c007ca

import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
import Theorems.hex_1f.hex_1c.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_pos_braid


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution (l1 l2 : List (Fin n × Fin n)) (x1 x2 y1 y2 z1 z2 : Fin n) (hxy : (x1, x2) ≠ (y1, y2))
    (hxz : (x1, x2) ≠ (z1, z2)) (hyz : (y1, y2) ≠ (z1, z2))
    (hx : (x1, x2) ∉ l1) (hy : (y1, y2) ∉ l1) (hz : (z1, z2) ∉ l1) (u1 u2 : Fin n) :
    (u1.val = x1.val ∧ u2.val = x2.val ∧
      (l1 ++ (x1, x2) :: (y1, y2) :: (z1, z2) :: l2).idxOf (u1, u2) = l1.length ∧
      (l1 ++ (z1, z2) :: (y1, y2) :: (x1, x2) :: l2).idxOf (u1, u2) = l1.length + 2) ∨
    (u1.val = y1.val ∧ u2.val = y2.val ∧
      (l1 ++ (x1, x2) :: (y1, y2) :: (z1, z2) :: l2).idxOf (u1, u2) = l1.length + 1 ∧
      (l1 ++ (z1, z2) :: (y1, y2) :: (x1, x2) :: l2).idxOf (u1, u2) = l1.length + 1) ∨
    (u1.val = z1.val ∧ u2.val = z2.val ∧
      (l1 ++ (x1, x2) :: (y1, y2) :: (z1, z2) :: l2).idxOf (u1, u2) = l1.length + 2 ∧
      (l1 ++ (z1, z2) :: (y1, y2) :: (x1, x2) :: l2).idxOf (u1, u2) = l1.length) ∨
    (¬ (u1.val = x1.val ∧ u2.val = x2.val) ∧ ¬ (u1.val = y1.val ∧ u2.val = y2.val) ∧
      ¬ (u1.val = z1.val ∧ u2.val = z2.val) ∧
      (l1 ++ (z1, z2) :: (y1, y2) :: (x1, x2) :: l2).idxOf (u1, u2) =
        (l1 ++ (x1, x2) :: (y1, y2) :: (z1, z2) :: l2).idxOf (u1, u2) ∧
      ((l1 ++ (x1, x2) :: (y1, y2) :: (z1, z2) :: l2).idxOf (u1, u2) < l1.length ∨
        l1.length + 3 ≤ (l1 ++ (x1, x2) :: (y1, y2) :: (z1, z2) :: l2).idxOf (u1, u2))) := by
  have hu : ∀ v1 v2 : Fin n, u1.val = v1.val ∧ u2.val = v2.val → (u1, u2) = (v1, v2) :=
    fun v1 v2 hh => Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)
  rcases cn_pos_braid l1 l2 (x1, x2) (y1, y2) (z1, z2) hxy hxz hyz hx hy hz (u1, u2) with
    ⟨e, h2, h3⟩ | ⟨e, h2, h3⟩ | ⟨e, h2, h3⟩ | ⟨e1, e2, e3, h3, h4⟩
  · rw [Prod.mk.injEq] at e
    exact Or.inl ⟨congrArg Fin.val e.1, congrArg Fin.val e.2, h2, h3⟩
  · rw [Prod.mk.injEq] at e
    exact Or.inr (Or.inl ⟨congrArg Fin.val e.1, congrArg Fin.val e.2, h2, h3⟩)
  · rw [Prod.mk.injEq] at e
    exact Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val e.1, congrArg Fin.val e.2, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨fun hh => e1 (hu _ _ hh), fun hh => e2 (hu _ _ hh),
      fun hh => e3 (hu _ _ hh), h3, h4⟩))
end Formalism.MainNotions.G.ExtremalProjector
