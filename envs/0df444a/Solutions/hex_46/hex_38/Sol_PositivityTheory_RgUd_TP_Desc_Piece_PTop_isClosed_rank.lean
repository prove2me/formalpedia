-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.PTop.isClosed_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:12.708699+00:00
-- url     : https://prove2.me/submissions/6ad5e885-f1de-42ed-bafc-0d140362a34f

import Definitions.hex_46.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceTop
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
import Theorems.hex_22.hex_d7.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_rank_eq_near
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
open Matrix Polynomial Topology
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PTop
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.PTop
theorem _root_.solution {X : Type} [TopologicalSpace X] {F : Set X} (hF : IsClosed F)
    {f : X → Matrix (Fin N) (Fin N) k} (hf : Continuous f) (hi : ∀ x ∈ F, IsIdempotentElem (f x)) (r : ℕ) :
    IsClosed {x | x ∈ F ∧ (f x).rank = r} := by
  apply isClosed_of_closure_subset
  intro x hx
  have hxF : x ∈ F := hF.closure_subset (closure_mono (fun y hy => hy.1) hx)
  obtain ⟨U, hU, hUe⟩ := rank_eq_near (hi x hxF)
  obtain ⟨y, hyU, hyF, hyr⟩ := mem_closure_iff_nhds.1 hx _ (hf.continuousAt.preimage_mem_nhds hU)
  exact ⟨hxF, (hUe _ hyU (hi y hyF)).symm.trans hyr⟩
end PositivityTheory.RgUd.TP.Desc.Piece.PTop
