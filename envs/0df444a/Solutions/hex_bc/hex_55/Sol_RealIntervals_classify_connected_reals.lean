-- Prove2me | solution 1 for RealIntervals.classify_connected_reals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:42:30.753442+00:00
-- url     : https://prove2.me/submissions/109a2a02-2f52-4828-a57f-97e392066e33

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_96.hex_17.Thm_RealIntervals_classify_connected_bounded_reals
import Theorems.hex_33.hex_01.Thm_RealIntervals_characterize_univ
import Theorems.hex_5e.hex_85.Thm_RealIntervals_classify_Ixi
import Theorems.hex_84.hex_76.Thm_RealIntervals_classify_Iix

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
open ConnectedRealClassification
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
    : isConnectedRealClassification X := by
  by_cases below : BddBelow X
  . by_cases above : BddAbove X
    . rcases classify_connected_bounded_reals conn above below with sing | bdd
      . let ⟨a, ha⟩ := sing
        use of_singleton a; exact ha
      . let ⟨I, hI⟩ := bdd
        use of_bounded_interval I; exact hI
    . rcases classify_Ixi conn below above with ⟨a, hIoi | hIci⟩
      . use of_Ioi a; exact hIoi
      . use of_Ici a; exact hIci
  . by_cases above : BddAbove X
    . rcases classify_Iix conn below above with ⟨a, hIio | hIic⟩
      . use of_Iio a
        exact hIio
      . use of_Iic a
        exact hIic
    . use of_univ
      exact characterize_univ conn below above
end RealIntervals
