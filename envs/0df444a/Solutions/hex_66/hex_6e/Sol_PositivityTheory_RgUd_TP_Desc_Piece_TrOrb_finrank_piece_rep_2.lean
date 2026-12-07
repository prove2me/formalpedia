-- Prove2me | solution 2 for PositivityTheory.RgUd.TP.Desc.Piece.TrOrb.finrank_piece_rep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:41.63403+00:00
-- url     : https://prove2.me/submissions/371e1038-849d-42d0-8d02-55adf929864b

import Mathlib
import Definitions.hex_a4.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_TrOrbA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrOrb
universe u
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {N : ℕ}
variable (ρ : A →ₐ[k] Matrix (Fin N) (Fin N) k)
theorem solution (e : A) : finrank k (piece (Rep ρ) e) = (ρ e).rank := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
