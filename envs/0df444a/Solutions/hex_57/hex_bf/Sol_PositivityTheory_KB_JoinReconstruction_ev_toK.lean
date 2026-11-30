-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.ev_toK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:16.726134+00:00
-- url     : https://prove2.me/submissions/d972c4c4-9b32-42a1-991c-0862a8262981

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {m : ℕ} (G : (Fin (m + 1) → GK L N) → ℝ) (Φ : (Fin (m + 1) → Pos L N) → ℝ)
    (hG : ∀ y, G y = Φ fun j => toP L N (y j) • one L N) (z : Chn (Gm L N) m) :
    ev (toK L N) G 1 z = ev (emb L N) Φ (one L N) z := by
  unfold ev
  refine Finsupp.sum_congr fun g _ => ?_
  rw [hG]
  congr 2
  funext j
  rw [smul_eq_mul, mul_one]
  rfl
end PositivityTheory.KB.JoinReconstruction
