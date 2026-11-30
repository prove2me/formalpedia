-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.second_fibre_homeomorph_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:32:17.860663+00:00
-- url     : https://prove2.me/submissions/93f45b73-e958-48a6-a40d-fd190117023a

import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Definitions.hex_4b.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OneFormsMapOfFunctorMorphismSmul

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
variable {hOH : OrbHom k} {hZ : CR Z} {x₀ : Matrix (Fin N) (Fin N) k} {hx₀ : x₀ ∈ piece D τ}
  {e₂ : GL (Fin N) k ⧸ GzS (Sx D x₀) ≃ₜ Orb (fun j => pe (D.a j) x₀)}
  (he₂ : ∀ g : GL (Fin N) k, ((e₂ g : Orb (fun j => pe (D.a j) x₀)) : Fin D.r → _) = fun j => cj g (pe (D.a j) x₀))
include he₂
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution (y : Fib (p2 D τ hOH hZ hx₀ e₂)) : (hY2 he₂ y).1 = (ew D y.1.1.1 y.1.1.2.1, y.1.1.2.2) := rfl
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
