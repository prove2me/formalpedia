-- Prove2me | solution 3 for BookProof.ChapterSirkTrotterKato.ofBounded_op
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:44:23.443055+00:00
-- url     : https://prove2.me/submissions/d5ebb15b-4f0b-4758-a277-8dcbcb7bf9d6

-- Generated from ChapterSirkTrotterKatoGalerkin.lean — theorem BookProof.ChapterSirkTrotterKato.ofBounded_op
import Mathlib
import Definitions.hex_b3.hex_e2.Def_ChapterSirkTrotterKatoGalerkin
open BookProof.ChapterSirkTrotterKato








noncomputable section

open Filter Topology


open BookProof.ChapterStoneResolvent BookProof.ChapterUnitaryTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem solution (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (x : H)
    (hx : x ∈ (ofBounded A hA).domain) : (ofBounded A hA).op ⟨x, hx⟩ = A x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofBounded; first | rfl | ring | abel | norm_num | simp_all | grind)
