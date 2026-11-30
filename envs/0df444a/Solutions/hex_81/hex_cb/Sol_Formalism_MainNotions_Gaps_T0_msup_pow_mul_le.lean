-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.msup_pow_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:44.901285+00:00
-- url     : https://prove2.me/submissions/6b301526-e867-40b2-9c75-7ab6f6346488

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Theorems.hex_e7.hex_19.Thm_Formalism_MainNotions_Gaps_T0_wadd_wsmul_zero
import Theorems.hex_03.hex_21.Thm_Formalism_MainNotions_Gaps_T0_wadd_wsmul_succ
import Theorems.hex_77.hex_dd.Thm_Formalism_MainNotions_Gaps_T0_msup_mul_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
namespace Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
private lemma smul_le_lemma_2 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A} (h1 : M ≤ P) (h2 : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h1 hm) (h2 hn)
end Formalism.MainNotions.Gaps.T0
end
end

set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (X : PJ D B P j) (wL : WeightFamilies.Wt D j) (n : ℕ) :
    ∀ w : WeightFamilies.Wt D j, X.Msup wL ^ n * X.Msup w ≤ X.Msup (wadd (wsmul n wL) w) := by
  induction n with
  | zero => intro w; rw [pow_zero, one_mul, wadd_wsmul_zero]
  | succ n ih =>
    intro w
    rw [pow_succ, mul_assoc, ← wadd_wsmul_succ]
    exact (smul_le_lemma_2 le_rfl (msup_mul_le X wL w)).trans (ih _)
end Formalism.MainNotions.Gaps.T0
