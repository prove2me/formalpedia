-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.umH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:33:11.356243+00:00
-- url     : https://prove2.me/submissions/dc5b30d7-d056-4c46-b614-7a30aee835fa

import Definitions.hex_9b.hex_45.Def_Formalism_WachLatticeTwists_SandwichH1Classes_InvariantsOfTwistedModule
import Definitions.hex_ba.hex_7a.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_CyclotomicInvariantsZeroStatement
import Definitions.hex_59.hex_c5.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_H0WeightInvariants
import Theorems.hex_3f.hex_9f.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_x_nzd
import Theorems.hex_d3.hex_9a.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_hat_inj
import Theorems.hex_65.hex_59.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_hat_one
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatUmH := by
  intro ℓ _ R r L En M0 h0 W F FH h hh
  have hs := FH.pH h hh
  have hG : W.Gm (R.p h) = 1 := by
    apply hat_inj R F
    rw [hat_one]
    have e : hat R (W.Gm (R.p h)) * W.Xx = W.Xx := by
      rw [show hat R (W.Gm (R.p h)) * W.Xx = ((W.Gm (R.p h)).map R.jA).map R.ι * W.Xx from rfl,
        ← W.W2, W.fixH _ hs]
    have := congrArg (fun M => M * W.Xi) e
    simp only [Matrix.mul_assoc, W.inv1, Matrix.mul_one] at this
    exact this
  have hc : R.ϑ (R.jA (R.cx (R.p h))) = 1 := by
    have h1 := congrArg R.ϑ (F.gx (R.p h))
    rw [FH.fixAs _ hs, map_mul] at h1
    have : R.ϑ (R.jA R.x) * (R.ϑ (R.jA (R.cx (R.p h))) - 1) = 0 := by
      rw [mul_sub, mul_one, mul_comm, ← h1, sub_self]
    exact sub_eq_zero.mp (x_nzd R F _ this)
  ext a b
  show R.ϑ (R.jA ((R.cx (R.p h)) ^ M0 * W.Gm (R.p h) a b)) = _
  rw [hG, map_mul, map_mul, map_pow, map_pow, hc, one_pow, one_mul]
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
