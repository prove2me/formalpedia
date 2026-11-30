-- Prove2me | solution 1 for Nikodym.LowerBound.sum_coeff_le_of_components
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:17:37.493343+00:00
-- url     : https://prove2.me/submissions/b28e4987-4906-4050-b3be-df9497bf07d1

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_ac.hex_9c.Thm_Nikodym_LowerBound_exists_sum_homHilbert_le_homHilbert_inf_add
import Theorems.hex_65.hex_6a.Thm_Nikodym_LowerBound_natDegree_sub_comp_X_sub_C_le
import Theorems.hex_d8.hex_4d.Thm_Nikodym_LowerBound_choosePoly_eval_natCast
import Theorems.hex_1e.hex_31.Thm_Nikodym_LowerBound_homHilbert_anti
import Theorems.hex_82.hex_76.Thm_Nikodym_LowerBound_homHilbert_sup_span_singleton_add
import Theorems.hex_09.hex_12.Thm_Nikodym_LowerBound_natDegree_choosePoly
import Theorems.hex_2a.hex_84.Thm_Polynomial_coeff_le_coeff_of_eventually_le
import Theorems.hex_2c.hex_db.Thm_Polynomial_coeff_sub_comp_X_sub_C
import Theorems.hex_cd.hex_e8.Thm_Polynomial_eval_comp_X_sub_C_natCast


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] {n : ℕ} (hn : 1 ≤ n)
    {Q₀ : Ideal (MvPolynomial (Fin N) K)} [Q₀.IsPrime]
    (hQ₀ : Q₀.IsHomogeneous (homogeneousSubmodule (Fin N) K)) (hdim₀ : quotDim Q₀ = n + 2)
    {G : MvPolynomial (Fin N) K} {e : ℕ} (hG : G.IsHomogeneous e) (hGQ : G ∉ Q₀)
    (𝒬 : Finset (Ideal (MvPolynomial (Fin N) K)))
    (h𝒬 : ∀ Q ∈ 𝒬, Q.IsPrime ∧ Q.IsHomogeneous (homogeneousSubmodule (Fin N) K) ∧
      quotDim Q = n + 1 ∧ Q₀ ⊔ Ideal.span {G} ≤ Q)
    {p₀ : Polynomial ℚ} (hp₀ : ∀ᶠ t : ℕ in Filter.atTop, (homHilbert Q₀ t : ℚ) = p₀.eval (t : ℚ))
    (hd₀ : p₀.natDegree ≤ n + 1)
    {p : Ideal (MvPolynomial (Fin N) K) → Polynomial ℚ}
    (hp : ∀ Q ∈ 𝒬, ∀ᶠ t : ℕ in Filter.atTop, (homHilbert Q t : ℚ) = (p Q).eval (t : ℚ))
    (hd : ∀ Q ∈ 𝒬, (p Q).natDegree ≤ n) :
    ∑ Q ∈ 𝒬, (p Q).coeff n ≤ e * (n + 1) * p₀.coeff (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hC⟩ := exists_sum_homHilbert_le_homHilbert_inf_add 𝒬 fun Q hQ ↦
    ⟨(h𝒬 Q hQ).1, (h𝒬 Q hQ).2.1, (h𝒬 Q hQ).2.2.1⟩
  have hle : Q₀ ⊔ Ideal.span {G} ≤ 𝒬.inf id := Finset.le_inf fun Q hQ ↦ (h𝒬 Q hQ).2.2.2
  -- the comparison polynomial
  have hqdeg : (p₀ - p₀.comp (Polynomial.X - Polynomial.C (e : ℚ)) +
      Polynomial.C (C : ℚ) * choosePoly m).natDegree ≤ m + 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le (natDegree_sub_comp_X_sub_C_le hd₀ _) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_choosePoly]
    omega
  have hSdeg : (∑ Q ∈ 𝒬, p Q).natDegree ≤ m + 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ hd
  have hev : ∀ᶠ t : ℕ in atTop, (∑ Q ∈ 𝒬, p Q).eval (t : ℚ) ≤
      (p₀ - p₀.comp (Polynomial.X - Polynomial.C (e : ℚ)) +
        Polynomial.C (C : ℚ) * choosePoly m).eval (t : ℚ) := by
    have h1 := (Filter.eventually_all_finset 𝒬).mpr hp
    have h2 : ∀ᶠ t : ℕ in atTop, (homHilbert Q₀ (t - e) : ℚ) = p₀.eval ((t - e : ℕ) : ℚ) :=
      (Filter.tendsto_sub_atTop_nat e).eventually hp₀
    filter_upwards [h1, hp₀, h2, Filter.eventually_ge_atTop e] with t ht hp₀t hp₀t' hte
    have hB : (homHilbert (Q₀ ⊔ Ideal.span {G}) t : ℚ) + homHilbert Q₀ (t - e) =
        homHilbert Q₀ t := by
      exact_mod_cast homHilbert_sup_span_singleton_add hQ₀ hG hGQ hte
    have hsum : ((∑ Q ∈ 𝒬, homHilbert Q t : ℕ) : ℚ) ≤
        ((homHilbert (Q₀ ⊔ Ideal.span {G}) t + C * (t + m).choose m : ℕ) : ℚ) := by
      exact_mod_cast (hC t).trans (Nat.add_le_add_right (homHilbert_anti hle t) _)
    push_cast at hsum
    rw [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp_X_sub_C_natCast p₀ hte, choosePoly_eval_natCast]
    calc ∑ Q ∈ 𝒬, (p Q).eval (t : ℚ) = ∑ Q ∈ 𝒬, (homHilbert Q t : ℚ) :=
          Finset.sum_congr rfl fun Q hQ ↦ (ht Q hQ).symm
      _ ≤ _ := by linarith
  have hcoeff := Polynomial.coeff_le_coeff_of_eventually_le hSdeg hqdeg hev
  have hchoose : (choosePoly m).coeff (m + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_choosePoly]; omega)
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul, hchoose, mul_zero,
    add_zero, Polynomial.coeff_sub_comp_X_sub_C hd₀] at hcoeff
  exact hcoeff.trans_eq (by ring)
end Nikodym.LowerBound
