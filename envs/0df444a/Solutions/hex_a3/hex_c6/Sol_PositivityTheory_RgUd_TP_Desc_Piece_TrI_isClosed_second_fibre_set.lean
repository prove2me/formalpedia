-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.isClosed_second_fibre_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:50:00.775906+00:00
-- url     : https://prove2.me/submissions/1dc5e556-a2d8-4cf2-971c-754b83af4af3

import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Definitions.hex_4b.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OneFormsMapOfFunctorMorphismSmul
import Theorems.hex_33.hex_8f.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_Continuous_swc
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_53.hex_36.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_isClosed_Ys


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.PfBern.Frob
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
  {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q) (τ : Fin D.m → ℕ)
variable {D τ}
variable (D τ)
variable {D τ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution (hOC : OrbClosed k) (hZ : CR Z) (x₀ : Matrix (Fin N) (Fin N) k) : IsClosed (Ys2 D τ x₀) := by
  have hYs := isClosed_Ys D hOC hZ τ fun g hg x hx => piece_inv_lemma hg hx
  refine (hYs.preimage (continuous_psi x₀)).inter ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_fst))
  · exact Continuous.swc D (continuous_fst.comp (continuous_psi x₀))
      (continuous_fst.comp (continuous_snd.comp (continuous_psi x₀)))
  · exact Continuous.ewc D (continuous_fst.comp (continuous_psi x₀))
      (continuous_fst.comp (continuous_snd.comp (continuous_psi x₀)))
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
