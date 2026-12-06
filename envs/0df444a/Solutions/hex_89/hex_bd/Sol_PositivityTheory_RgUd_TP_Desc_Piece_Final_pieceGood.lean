-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.Final.pieceGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:09:43.125513+00:00
-- url     : https://prove2.me/submissions/6102f34d-b3a2-4771-8edd-a79470494721

import Definitions.hex_f8.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_RootsFinite
import Definitions.hex_b6.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_TwFin
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
import Definitions.hex_5e.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_RatioOf
import Definitions.hex_ce.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_Transfer
import Definitions.hex_62.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_FrobProof
import Definitions.hex_7c.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceGood
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_e0.hex_37.Thm_PositivityTheory_PfBern_Frob_frobeniusReciprocity
import Theorems.hex_ce.hex_87.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PAsm2_pieceGood_of
import Theorems.hex_f9.hex_f4.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PDich_dich
import Theorems.hex_1c.hex_fa.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PSect_sect
import Theorems.hex_05.hex_74.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_pieceTop
import Theorems.hex_07.hex_4e.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTr_transfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.Final
open PositivityTheory.RgUd.TP.Desc
namespace PositivityTheory.RgUd.TP.Desc.Piece.Final
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    PieceGood k :=
  PositivityTheory.RgUd.TP.Desc.Piece.PAsm2.pieceGood_of k PositivityTheory.PfBern.Frob.frobeniusReciprocity (PositivityTheory.RgUd.TP.Desc.Piece.PSect.sect k)
    (PositivityTheory.RgUd.TP.Desc.Piece.PTop.pieceTop k) (PositivityTheory.RgUd.TP.Desc.Piece.PDich.dich k)
    (PositivityTheory.RgUd.TP.Desc.Piece.PTr.transfer k)
end PositivityTheory.RgUd.TP.Desc.Piece.Final
