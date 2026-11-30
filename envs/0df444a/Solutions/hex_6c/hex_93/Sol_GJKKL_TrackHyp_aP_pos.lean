-- Prove2me | solution 1 for GJKKL.TrackHyp.aP_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:41:20.854714+00:00
-- url     : https://prove2.me/submissions/46827a4d-5701-492c-b757-1f7dca316ac8

module
public import Definitions.hex_0f.hex_a3.Def_GJKKL_Trajectory_Increments
public import Definitions.hex_62.hex_6f.Def_GJKKL_History_FirstFailure
public import Definitions.hex_25.hex_76.Def_GJKKL_Greedy_Counting
public import Definitions.hex_eb.hex_3c.Def_GJKKL_Trajectory_Tracking

set_option autoImplicit true
@[expose] public section
public section
open GJKKL
open Finset History Pseudorandom
variable {V : Type*} [Fintype V] [DecidableEq V]
open GJKKL.TrackHyp
variable {H : Finset (Finset V)} {k c : ℕ} {dh δ : ℕ → ℝ} {T : ℕ} {B lam C s : ℝ}
  (hyp : TrackHyp H k c dh δ T B lam C s)
include hyp
namespace GJKKL.TrackHyp
theorem _root_.solution {t : ℕ} (ht : t < T) : 0 < aPar V k t := by linarith [hyp.aP_ge t ht]
end GJKKL.TrackHyp
