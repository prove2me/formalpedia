-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.gp_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:54.836565+00:00
-- url     : https://prove2.me/submissions/f7cef281-c6a9-4ddd-8b3e-15f55cde2f22

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
import Theorems.hex_db.hex_d0.Thm_PositivityTheory_RgHe_Dec_hc_shift
import Theorems.hex_13.hex_64.Thm_PositivityTheory_RgHe_Dec_gap_shift
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
namespace PositivityTheory.RgHe.Dec
theorem _root_.solution {ε : Fin (n + 1) → Bool} {lam : Fin (n + 1) → ℝ} {ε' : Fin n → Bool} {mu : Fin n → ℝ}
    {e : Fin n ⊕ Unit ≃ Fin (n + 1)} (hG : Gp ε lam ε' mu e) {b : Fin (n + 1) ⊕ Fin n → ℕ} (hb : Mono lam mu b) :
    Gp ε (shL lam b) ε' (shM mu b) e :=
  ⟨hG.fits, hG.two, hG.neg, hG.le, hc_shift hG.hc _ fun i j h => hb (Sum.inl i) (Sum.inl j) h,
    hc_shift hG.hc' _ fun i j h => hb (Sum.inr i) (Sum.inr j) h,
    gap_shift hG.gap _ fun i j h => hb (Sum.inl i) (Sum.inl j) h,
    gap_shift hG.gap' _ fun i j h => hb (Sum.inr i) (Sum.inr j) h⟩
end PositivityTheory.RgHe.Dec
