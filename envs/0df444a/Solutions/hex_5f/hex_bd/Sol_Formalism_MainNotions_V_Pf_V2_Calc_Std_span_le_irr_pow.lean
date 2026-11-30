-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.Std.span_le_irr_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:47.960061+00:00
-- url     : https://prove2.me/submissions/36e85a58-3527-4df5-b6c5-17af6e9cc514

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_f7.hex_90.Thm_Formalism_MainNotions_V_Pf_V2_Calc_e_nonneg
import Theorems.hex_80.hex_34.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_span_add_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace Std
theorem _root_.solution [IsLocalRing B] (h : Std 𝒜) (N : ℕ) :
    ∀ m, 0 ≤ m → Ideal.span (𝒜 (m + N • ∑ i, e i) : Set R) ≤ Irr 𝒜 ^ N := by
  induction N with
  | zero => intro m _; simp
  | succ N ih =>
    intro m hm
    have h1 : m + (N + 1) • ∑ i, e i = (m + N • ∑ i, e i) + ∑ i, e i := by
      rw [succ_nsmul, add_assoc]
    have hu : (0 : Deg k) ≤ ∑ i, e i := Finset.sum_nonneg fun j _ => e_nonneg j
    have hnn : 0 ≤ m + N • ∑ i, e i := add_nonneg hm (nsmul_nonneg hu N)
    rw [h1, pow_succ]
    exact (h.span_add_sum Finset.univ _ hnn).trans (Ideal.mul_mono_left (ih m hm))
end Std
end Formalism.MainNotions.V.Pf.V2.Calc
