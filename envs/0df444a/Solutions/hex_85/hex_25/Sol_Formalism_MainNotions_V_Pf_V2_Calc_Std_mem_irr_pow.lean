-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.Std.mem_irr_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:46:21.155404+00:00
-- url     : https://prove2.me/submissions/6aec8887-27e9-4adf-a7cc-414e3865250d

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_fc.hex_65.Thm_Formalism_MainNotions_V_Pf_V2_Calc_sum_e
import Theorems.hex_5f.hex_bd.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_span_le_irr_pow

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
theorem _root_.solution [IsLocalRing B] (h : Std 𝒜) (N : ℕ) (n : Deg k)
    (hn : ∀ i, (N : ℤ) ≤ n i) {a : R} (ha : a ∈ 𝒜 n) : a ∈ Irr 𝒜 ^ N := by
  have h0 : 0 ≤ n - N • ∑ i, e i := by
    intro i
    rw [sum_e]
    rw [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
    exact sub_nonneg.2 (hn i)
  have h1 := h.span_le_irr_pow N _ h0
  rw [sub_add_cancel] at h1
  exact h1 (Ideal.subset_span ha)
end Std
end Formalism.MainNotions.V.Pf.V2.Calc
