-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.isClosed_Ys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:26.586759+00:00
-- url     : https://prove2.me/submissions/658aac79-a6fb-40d2-a6ad-6ecf85e7eb4e

import Definitions.hex_f4.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsPretransitiveActO
import Definitions.hex_1a.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OrbitBaseIdempotentRank
import Theorems.hex_19.hex_d8.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_continuous_et
import Theorems.hex_f1.hex_6d.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_orbit_base_idempotent_rank
import Theorems.hex_ca.hex_f1.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_Ys_eq
import Theorems.hex_7a.hex_d8.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_isClosed_orbit_base
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_46.hex_38.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PTop_isClosed_rank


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
variable {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q)
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution (hO : OrbClosed k) (hZ : CR Z) (τ : Fin D.m → ℕ)
    (hP : ∀ g ∈ Gz Z, ∀ x ∈ piece D τ, g.val * x * g⁻¹.val ∈ piece D τ) : IsClosed (Ys D τ) := by
  rw [Ys_eq D τ hP]
  have hF := isClosed_orbit_base D hO hZ
  exact hF.inter (isClosed_iInter fun t => isClosed_rank hF ((continuous_et D t).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))) (fun p hp => (orbit_base_idempotent_rank D hp t).1) _)
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
