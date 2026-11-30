-- Prove2me | solution 1 for Nikodym.LowerBound.exists_linear_forms_quotDim_sup_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:48:15.596776+00:00
-- url     : https://prove2.me/submissions/a3429544-19eb-46f4-bd18-e2815fac8107

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_7b.hex_94.Thm_Nikodym_LowerBound_IsHomogeneous_minimalPrimes_isHomogeneous
import Theorems.hex_d7.hex_3d.Thm_Nikodym_LowerBound_le_idealOfVars_of_isHomogeneous_of_ne_top
import Theorems.hex_40.hex_2a.Thm_Nikodym_LowerBound_isHomogeneous_span_range
import Theorems.hex_3e.hex_51.Thm_Nikodym_LowerBound_sup_span_range_ne_top
import Theorems.hex_3b.hex_03.Thm_Nikodym_LowerBound_exists_linear_form_notMem
import Theorems.hex_23.hex_1c.Thm_Nikodym_LowerBound_quotDim_sup_span_singleton_lt
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] :
    ∀ (k : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), J ≠ ⊤ →
      J.IsHomogeneous (homogeneousSubmodule (Fin n) K) → quotDim J ≤ k →
      ∃ y : Fin k → MvPolynomial (Fin n) K,
        (∀ i, (y i).IsHomogeneous 1) ∧ quotDim (J ⊔ Ideal.span (Set.range y)) = 0
  | 0, J, _, _, hk => by
    refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
    exact Nat.eq_zero_of_le_zero hk
  | k + 1, J, hJ, hJh, hk => by
    by_cases h0 : quotDim J = 0
    · refine ⟨fun _ ↦ 0, fun _ ↦ isHomogeneous_zero _ _ _, ?_⟩
      rw [Set.range_const, Ideal.span_singleton_zero, sup_bot_eq]
      exact h0
    · have hpos : 1 ≤ quotDim J := Nat.one_le_iff_ne_zero.mpr h0
      set S : Set (Ideal (MvPolynomial (Fin n) K)) :=
        {p | p ∈ J.minimalPrimes ∧ p ≠ idealOfVars (Fin n) K} with hS
      have hfin : S.Finite :=
        (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset fun p hp ↦ hp.1
      haveI := hfin.to_subtype
      obtain ⟨y₀, hy₀1, hy₀⟩ := exists_linear_form_notMem (fun p : S ↦ p.1) fun p hle ↦ by
        haveI := p.2.1.1.1
        have hph := IsHomogeneous.minimalPrimes_isHomogeneous _ hJh p.2.1
        exact p.2.2 (le_antisymm (le_idealOfVars_of_isHomogeneous_of_ne_top p.2.1.1.1.ne_top hph)
          hle)
      have hlt : quotDim (J ⊔ Ideal.span {y₀}) < quotDim J :=
        quotDim_sup_span_singleton_lt hJ hJh hpos hy₀1 fun p hp hpm ↦ hy₀ ⟨p, hp, hpm⟩
      have hJ₁ : J ⊔ Ideal.span {y₀} ≠ ⊤ := by
        have h := sup_span_range_ne_top hJ hJh (y := fun _ : Fin 1 ↦ y₀) (fun _ ↦ hy₀1)
        rwa [Set.range_const] at h
      have hJ₁h : (J ⊔ Ideal.span {y₀}).IsHomogeneous (homogeneousSubmodule (Fin n) K) := by
        have h := hJh.sup (isHomogeneous_span_range (y := fun _ : Fin 1 ↦ y₀) (fun _ ↦ hy₀1))
        rwa [Set.range_const] at h
      obtain ⟨y', hy', h0'⟩ :=
        solution k (J ⊔ Ideal.span {y₀}) hJ₁ hJ₁h (by omega)
      refine ⟨Fin.cons y₀ y', fun i ↦ ?_, ?_⟩
      · refine Fin.cases hy₀1 (fun j ↦ ?_) i
        simpa using hy' j
      · rw [Fin.range_cons, Ideal.span_insert, ← sup_assoc]
        exact h0'
end Nikodym.LowerBound
