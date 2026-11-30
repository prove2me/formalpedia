-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosSign_swap_666ff3196b39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:35.895983+00:00
-- url     : https://prove2.me/submissions/9962a038-c768-4b07-9c6a-22f0b369c42c

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_4b.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosSign_insert_lt_d3d1f9ece67a
import Theorems.hex_a2.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosSign_insert_gt_12f708c1c43a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
theorem _root_.solution {R : ℕ} {J : Finset (Fin R)} {j j' : Fin R} (hj : j ∉ J) (hj' : j' ∉ J) (hne : j ≠ j') :
    kosSign J j * kosSign (insert j J) j' = -(kosSign J j' * kosSign (insert j' J) j) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [kosSign_insert_lt hj h, kosSign_insert_gt h]; ring
  · rw [kosSign_insert_gt h, kosSign_insert_lt hj' h]; ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
