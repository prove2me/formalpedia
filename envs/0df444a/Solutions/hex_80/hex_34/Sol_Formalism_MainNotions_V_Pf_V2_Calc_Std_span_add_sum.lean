-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.Std.span_add_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:50.400394+00:00
-- url     : https://prove2.me/submissions/bf863e23-6fb1-4e5d-9f84-e9cd52230c03

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_f7.hex_90.Thm_Formalism_MainNotions_V_Pf_V2_Calc_e_nonneg
import Theorems.hex_20.hex_c6.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_span_add_e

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
theorem _root_.solution [IsLocalRing B] (h : Std 𝒜) (S : Finset (Fin k)) :
    ∀ m, 0 ≤ m → Ideal.span (𝒜 (m + ∑ i ∈ S, e i) : Set R) ≤
      Ideal.span (𝒜 m : Set R) * ∏ i ∈ S, Ideal.span (𝒜 (e i) : Set R) := by
  induction S using Finset.induction_on with
  | empty => intro m _; simp
  | insert i S hi ih =>
    intro m hm
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 : m + (e i + ∑ j ∈ S, e j) = (m + ∑ j ∈ S, e j) + e i := by abel
    rw [h1]
    have hnn : 0 ≤ m + ∑ j ∈ S, e j :=
      add_nonneg hm (Finset.sum_nonneg fun j _ => e_nonneg j)
    calc Ideal.span (𝒜 (m + ∑ j ∈ S, e j + e i) : Set R)
        ≤ Ideal.span (𝒜 (m + ∑ j ∈ S, e j) : Set R) * Ideal.span (𝒜 (e i) : Set R) :=
          h.span_add_e _ _ hnn
      _ ≤ (Ideal.span (𝒜 m : Set R) * ∏ j ∈ S, Ideal.span (𝒜 (e j) : Set R)) *
            Ideal.span (𝒜 (e i) : Set R) := Ideal.mul_mono_left (ih m hm)
      _ = _ := by rw [mul_assoc, mul_comm (∏ j ∈ S, Ideal.span (𝒜 (e j) : Set R))]
end Std
end Formalism.MainNotions.V.Pf.V2.Calc
