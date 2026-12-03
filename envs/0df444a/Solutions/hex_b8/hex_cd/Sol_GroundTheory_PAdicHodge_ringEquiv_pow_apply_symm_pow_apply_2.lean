-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ringEquiv_pow_apply_symm_pow_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:04.334542+00:00
-- url     : https://prove2.me/submissions/cf86cea5-7fb8-4ff3-a48c-a4aff56b1899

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
omit [CharP R p] [PerfectRing R p]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {S : Type*} [Semiring S] (f : S ≃+* S) (n : ℕ)
    (y : S) : (f ^ n) ((f.symm ^ n) y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ', RingAut.mul_apply, RingAut.mul_apply, RingEquiv.apply_symm_apply, ih]
end GroundTheory.PAdicHodge
