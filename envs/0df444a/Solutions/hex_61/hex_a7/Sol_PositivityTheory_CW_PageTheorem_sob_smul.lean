-- Prove2me | solution 1 for PositivityTheory.CW.PageTheorem.sob_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:36:31.18104+00:00
-- url     : https://prove2.me/submissions/5ff93b05-b821-483b-86f5-60fabc8f0ecc

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
import Theorems.hex_a0.hex_8b.Thm_GlobalTheory_TypeSum_Dw_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.PageTheorem
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
namespace PositivityTheory.CW.PageTheorem
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (S : List (List (Mx n))) (hS : Words (lieSet ε) S) (c : ℂ) {a : H}
    (ha : Sm ε σ a) : sobNorm σ S (c • a) = ‖c‖ * sobNorm σ S a := by
  unfold sobNorm
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  have e : l.foldr (dRep σ) (c • a) = c • l.foldr (dRep σ) a := Dw_smul hσ (hS l hl) c ha
  rw [e, norm_smul]
end PositivityTheory.CW.PageTheorem
