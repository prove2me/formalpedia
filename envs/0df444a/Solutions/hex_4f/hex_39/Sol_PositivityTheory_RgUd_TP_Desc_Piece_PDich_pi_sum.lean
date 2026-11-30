-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.PDich.pi_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:01:10.44683+00:00
-- url     : https://prove2.me/submissions/71dd8ed7-cf6c-49d6-9a5f-6f87fd3bb94c

import Definitions.hex_91.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_PieceGood
import Definitions.hex_f1.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PiBelow
import Theorems.hex_4d.hex_a4.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PDich_pi_below
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PDich
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
variable {A : Subalgebra k (Matrix (Fin N) (Fin N) k)}
namespace PositivityTheory.RgUd.TP.Desc.Piece.PDich
theorem _root_.solution (hA : CR A) : ∑ e ∈ (pi_fin hA).toFinset, e = 1 := by
  set s := ∑ e ∈ (pi_fin hA).toFinset, e with hs
  have hsA : s ∈ A := A.sum_mem fun e he => ((pi_fin hA).mem_toFinset.mp he).1
  have hps : ∀ p ∈ primIdem A, p * s = p := by
    intro p hp
    rw [hs, Finset.mul_sum, Finset.sum_eq_single p]
    · exact hp.2.1.eq
    · intro j hj hjp
      exact pi_orth hA hp ((pi_fin hA).mem_toFinset.mp hj) (Ne.symm hjp)
    · intro h; exact absurd ((pi_fin hA).mem_toFinset.mpr hp) h
  have hss : s * s = s := by
    rw [hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    exact hps e ((pi_fin hA).mem_toFinset.mp he)
  by_contra hne
  have hu0 : 1 - s ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  have hui : IsIdempotentElem (1 - s) := by
    unfold IsIdempotentElem
    rw [sub_mul, one_mul, mul_sub, mul_one, hss, sub_self, sub_zero]
  obtain ⟨p, hp, hpu⟩ := pi_below hA _ (1 - s) rfl (A.sub_mem A.one_mem hsA) hui hu0
  rw [mul_sub, mul_one, hps p hp, sub_self] at hpu
  exact hp.2.2.1 hpu.symm
end PositivityTheory.RgUd.TP.Desc.Piece.PDich
