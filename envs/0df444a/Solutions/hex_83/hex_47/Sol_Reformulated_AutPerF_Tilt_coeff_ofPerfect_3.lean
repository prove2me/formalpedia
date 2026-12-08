-- Prove2me | solution 3 for Reformulated.AutPerF.Tilt.coeff_ofPerfect
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:19.432767+00:00
-- url     : https://prove2.me/submissions/d13595f0-9e6c-4b22-8ac6-a000055332fc

import Mathlib
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_20.hex_d4.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v w
variable (p : ℕ) [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)]
variable {k : Type w} [CommRing k] [CharP k p] [PerfectRing k p]
variable {p}
theorem solution (f : k →+* R ⧸ span {(p : R)}) (n : ℕ) (a : k) :
    PreTilt.coeff n (Tilt.ofPerfect p f a) = f ((frobeniusEquiv k p).symm^[n] a) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold PreTilt.coeff; try unfold Tilt.ofPerfect; try unfold frobeniusEquiv; first | rfl | omega | ring | norm_num | simp_all | grind)
