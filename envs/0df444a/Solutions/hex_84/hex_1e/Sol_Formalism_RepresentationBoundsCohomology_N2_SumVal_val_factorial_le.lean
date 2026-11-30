-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.SumVal.val_factorial_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:35:32.865186+00:00
-- url     : https://prove2.me/submissions/ad5ec2e1-f38d-4473-9bd9-7028441e3483

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_be.hex_1e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SumVal
import Theorems.hex_ff.hex_2b.Thm_Formalism_RepresentationBoundsCohomology_N2_SumVal_one_lt_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.SumVal
open Finset
variable (ℓ : ℕ) [Fact ℓ.Prime]
namespace Formalism.RepresentationBoundsCohomology.N2.SumVal
theorem _root_.solution (w : ℕ) :
    (padicValNat ℓ w.factorial : ℝ) ≤ (w : ℝ) / ((ℓ : ℝ) - 1) := by
  have h := sub_one_mul_padicValNat_factorial (p := ℓ) w
  have h' : (ℓ - 1) * padicValNat ℓ w.factorial ≤ w := by rw [h]; exact Nat.sub_le _ _
  have hl := one_lt_cast ℓ
  rw [le_div_iff₀ (by linarith)]
  have e : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (Fact.out : ℓ.Prime).one_lt.le]; simp
  have h2 : (((ℓ - 1) * padicValNat ℓ w.factorial : ℕ) : ℝ) ≤ w := by exact_mod_cast h'
  rw [Nat.cast_mul, e] at h2
  linarith
end Formalism.RepresentationBoundsCohomology.N2.SumVal
