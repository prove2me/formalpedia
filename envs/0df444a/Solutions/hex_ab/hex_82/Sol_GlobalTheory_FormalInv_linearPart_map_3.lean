-- Prove2me | solution 3 for GlobalTheory.FormalInv.linearPart_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:07.564003+00:00
-- url     : https://prove2.me/submissions/c84a63d3-5f5a-4a26-99de-da18b7c6eedd

import Mathlib
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries Finsupp
noncomputable section
open GlobalTheory GlobalTheory.FormalInv
variable {σ τ υ ι : Type*} {R : Type*} [CommRing R]
theorem solution {S : Type*} [CommRing S] (φ : R →+* S) (u : ι → MvPowerSeries σ R) :
    linearPart (fun i => MvPowerSeries.map φ (u i)) = (linearPart u).map φ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold linearPart; try unfold MvPowerSeries.map; try unfold map; first | rfl | ring | abel | norm_num | simp_all | grind)
