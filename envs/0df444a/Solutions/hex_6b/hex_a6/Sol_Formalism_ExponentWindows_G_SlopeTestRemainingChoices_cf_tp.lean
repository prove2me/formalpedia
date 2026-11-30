-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_tp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:38:53.624796+00:00
-- url     : https://prove2.me/submissions/aef5a99f-33ea-4e5f-aa94-b82a90738315

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (g : ℤ) (f : Amb LL Ks D) (i : ℤ) : cf (tp Ks g • f) i = cf f (i - g) := by
  first
    | (have h := HahnModule.coeff_single_smul_vadd (r := (1 : Ks)) (x := f) (a := i - g) (b := g)
       simp only [vadd_eq_add, one_smul, sub_add_cancel, add_sub_cancel] at h
       exact h)
    | (have h := HahnModule.coeff_single_smul_vadd (r := (1 : Ks)) (x := f) (a := i - g) (b := g)
       simp only [vadd_eq_add, one_smul, sub_add_cancel, add_sub_cancel, add_comm] at h
       simpa [cf, tp] using h)
    | (have h := HahnModule.coeff_single_smul_add (r := (1 : Ks)) (x := f) (a := i - g) (b := g)
       simp only [vadd_eq_add, one_smul, sub_add_cancel, add_sub_cancel] at h
       exact h)
    | (have h := HahnModule.coeff_single_smul_add (r := (1 : Ks)) (x := f) (a := i - g) (b := g)
       simp only [vadd_eq_add, one_smul, sub_add_cancel, add_sub_cancel, add_comm] at h
       simpa [cf, tp] using h)
    | (have h := HahnModule.single_smul_coeff_add (r := (1 : Ks)) (x := f) (a := i - g) (b := g)
       simp only [vadd_eq_add, one_smul, sub_add_cancel, add_sub_cancel] at h
       exact h)
    | (have h := HahnModule.single_smul_coeff_add (r := (1 : Ks)) (x := f) (a := i - g) (b := g)
       simp only [vadd_eq_add, one_smul, sub_add_cancel, add_sub_cancel, add_comm] at h
       simpa [cf, tp] using h)
    | (have h := HahnModule.coeff_single_smul (r := (1 : Ks)) (x := f) (a := i - g) (b := g)
       simp only [vadd_eq_add, one_smul, sub_add_cancel, add_sub_cancel] at h
       exact h)
    | (have h := HahnModule.coeff_single_smul (r := (1 : Ks)) (x := f) (a := i - g) (b := g)
       simp only [vadd_eq_add, one_smul, sub_add_cancel, add_sub_cancel, add_comm] at h
       simpa [cf, tp] using h)
    | simp [cf, tp, HahnModule.coeff_single_smul_vadd]
    | simp [cf, tp]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
