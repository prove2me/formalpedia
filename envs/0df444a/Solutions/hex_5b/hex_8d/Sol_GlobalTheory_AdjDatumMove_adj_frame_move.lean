-- Prove2me | solution 1 for GlobalTheory.AdjDatumMove.adj_frame_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:41.529418+00:00
-- url     : https://prove2.me/submissions/9ee440ac-4d7a-440a-b9ff-187e97acd056

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Theorems.hex_31.hex_08.Thm_GlobalTheory_AdjDatumMove_adj_move
import Theorems.hex_2c.hex_02.Thm_GlobalTheory_AdjDatumMove_frame_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {κ : Type} [CommRing κ] {n r : ℕ}
namespace GlobalTheory.AdjDatumMove
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (c : A →+* A) (f : A →+* B) {a b : ℕ}
    (G' g gi : Matrix (Fin a) (Fin a) A) (H h hi : Matrix (Fin b) (Fin b) A) (x : Matrix (Fin b) (Fin a) A)
    (β y : Matrix (Fin a) (Fin a) B) (γ z : Matrix (Fin b) (Fin b) B)
    (h1 : G' * (gi.map c).transpose = g * G') (h2 : H * hi = (h.map c).transpose * H)
    (h3 : β * g.map f = y * β) (h4 : hi.map f * γ = γ * z) :
    β * (G' * ((h * x * gi).map c).transpose * H).map f * γ =
      y * (β * (G' * (x.map c).transpose * H).map f * γ) * z := by
  rw [adj_move c G' g gi H h hi x h1 h2]
  exact frame_move f g hi _ β y γ z h3 h4
end GlobalTheory.AdjDatumMove
