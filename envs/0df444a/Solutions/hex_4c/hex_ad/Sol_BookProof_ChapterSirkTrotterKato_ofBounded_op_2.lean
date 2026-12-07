-- Prove2me | solution 2 for BookProof.ChapterSirkTrotterKato.ofBounded_op
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:13:15.601208+00:00
-- url     : https://prove2.me/submissions/235f0fab-7338-4336-bf11-4e5a9fd922ca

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
