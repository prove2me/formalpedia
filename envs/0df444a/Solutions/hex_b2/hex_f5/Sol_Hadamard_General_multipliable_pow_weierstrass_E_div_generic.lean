-- Prove2me | solution 1 for Hadamard.General.multipliable_pow_weierstrass_E_div_generic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:07.219865+00:00
-- url     : https://prove2.me/submissions/eb4b98a3-defe-4f4a-9fe3-7812aa591017

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_46.hex_74.Thm_Hadamard_OrderOne_multipliable_weierstrass_E_of_summable_inv_norm_pow

section
open scoped BigOperators
open Complex Real Filter Topology
namespace Hadamard
namespace General
private lemma summable_sigma_inv_norm_pow_generic
    {ι : Type 0} {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1))) :
    Summable (fun j : Σ i : ι, Fin (m i) => (1 : ℝ) / ‖z j.1‖ ^ (p + 1)) := by
  classical
  have hnonneg : ∀ j : Σ i : ι, Fin (m i),
      0 ≤ (1 : ℝ) / ‖z j.1‖ ^ (p + 1) := fun j => by positivity
  refine (summable_sigma_of_nonneg hnonneg).2 ?_
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  refine hsum.congr (fun i => ?_)
  have heq :
      (fun b : Fin (m i) =>
          (1 : ℝ) / ‖z (⟨i, b⟩ : Σ i : ι, Fin (m i)).1‖ ^ (p + 1))
        = (fun _ : Fin (m i) => (1 : ℝ) / ‖z i‖ ^ (p + 1)) := by
    funext b; rfl
  rw [tsum_fintype, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]
end General
end Hadamard
set_option linter.style.longFile 3400
end

set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    Multipliable
      (fun i : ι => weierstrass_E p (s / z i) ^ m i) := by
  classical
  have hz0_sigma : ∀ j : Σ i : ι, Fin (m i), z j.1 ≠ 0 := fun j => hz0 j.1
  have hsum_sigma := summable_sigma_inv_norm_pow_generic (z := z) (m := m) (p := p) hsum
  have hmul_sigma :
      Multipliable
        (fun j : Σ i : ι, Fin (m i) => weierstrass_E p (s / z j.1)) :=
    Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
      (z := fun j : Σ i : ι, Fin (m i) => z j.1) (p := p) hz0_sigma hsum_sigma s
  have hmul_inner :
      ∀ i : ι, Multipliable
        (fun k : Fin (m i) =>
          weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1)) :=
    fun _ => Multipliable.of_finite
  -- Outer multipliability via `sigma'`.
  have houter_mul :
      Multipliable
        (fun i : ι =>
          ∏' k : Fin (m i),
            weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1)) :=
    hmul_sigma.sigma' hmul_inner
  -- Reduce inner finite product to a power.
  have houter_eq :
      (fun i : ι =>
          ∏' k : Fin (m i),
            weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1))
        = (fun i : ι => weierstrass_E p (s / z i) ^ m i) := by
    funext i
    have hconst :
        (fun k : Fin (m i) =>
            weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1))
          = (fun _ : Fin (m i) => weierstrass_E p (s / z i)) := by
      funext k; rfl
    rw [hconst, tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [houter_eq] at houter_mul
  exact houter_mul
end Hadamard.General
