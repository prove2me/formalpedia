-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_heterogeneous_credit_scheme_system_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:23:06.922869+00:00
-- url     : https://prove2.me/submissions/67706bee-31cd-4f83-b48e-0a174a332c03

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_18.hex_9b.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_tolls_system_optimum

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (hα : ∀ i, 0 < α i) (t : E → ℝ → ℝ)
    (ht : ∀ e, StrictMonoOn (fun z => z * t e z) (Set.Ici 0))
    (xs : N.Flow) (hxs : xs ∈ N.feasible)
    (hSO : ∀ x ∈ N.feasible,
      ∑ e, (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) *
          t e (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) ≤
        ∑ e, (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip) *
          t e (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip)) :
    ∃ (κ : E → ℝ) (B lam : ℝ) (u : N.Flow), (∀ e, 0 ≤ κ e) ∧ 0 < lam ∧ u ∈ N.feasible ∧
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip =
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) ∧
      N.IsWardrop (fun x ip =>
          ∑ e ∈ Finset.univ.filter (uses ip),
              t e (∑ jq ∈ Finset.univ.filter (fun jq => uses jq e), x jq) +
            α ip.1 * lam * ∑ e ∈ Finset.univ.filter (uses ip), κ e) u ∧
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), κ e) * u ip ≤ B ∧
      lam * (∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), κ e) * u ip - B) = 0 := by
  obtain ⟨u, hu, hL, θ, hθ, hW⟩ :=
    section_1_2_heterogeneous_tolls_system_optimum N uses α hα t ht xs hxs hSO
  refine ⟨θ, ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), θ e) * u ip, 1, u, hθ, one_pos, hu, hL,
    ?_, le_rfl, by ring⟩
  simpa only [mul_one] using hW
