-- Prove2me | solution 3 for GroundTheory.PAdicHodge.WittVector.frobeniusEquiv_symm_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:00.697532+00:00
-- url     : https://prove2.me/submissions/259c0033-67fc-4f60-866c-5bd81cac86a1

import Mathlib
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
theorem solution (x : WittVector p R) (n : ℕ) :
    ((WittVector.frobeniusEquiv p R).symm x).coeff n = (_root_.frobeniusEquiv R p).symm (x.coeff n) := by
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
  | (try unfold WittVector.frobeniusEquiv; try unfold symm; try unfold coeff; first | rfl | omega | ring | norm_num | simp_all | grind)
