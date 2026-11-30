-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.ne_zero_iff_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:23.038943+00:00
-- url     : https://prove2.me/submissions/8bbe547c-ab41-4a81-b795-39a46328c6bd

import Definitions.hex_f4.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsPretransitiveActO
import Definitions.hex_1a.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OrbitBaseIdempotentRank
import Theorems.hex_ba.hex_6d.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_eq_zero_of_rank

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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution {A : Matrix (Fin N) (Fin N) k} : A ≠ 0 ↔ A.rank ≠ 0 :=
  ⟨fun h h0 => h (eq_zero_of_rank h0), fun h h0 => h (by rw [h0, Matrix.rank_zero])⟩
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
