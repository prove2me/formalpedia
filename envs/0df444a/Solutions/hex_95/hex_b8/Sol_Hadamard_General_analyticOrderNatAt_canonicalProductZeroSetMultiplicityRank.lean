-- Prove2me | solution 1 for Hadamard.General.analyticOrderNatAt_canonicalProductZeroSetMultiplicityRank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:58.428609+00:00
-- url     : https://prove2.me/submissions/0798b231-527d-477c-bdb4-6b44214dd9ab

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_36.hex_07.Thm_Hadamard_General_tprod_sigma_weierstrass_E_eq_tprod_pow_generic
import Theorems.hex_87.hex_f9.Thm_Hadamard_General_analyticOrderNatAt_weierstrass_E_div
import Theorems.hex_63.hex_a0.Thm_Hadamard_General_canonicalProductZeroSetMultiplicityRank_eq_tprod_pow
import Theorems.hex_ce.hex_15.Thm_Hadamard_General_tprod_pow_weierstrass_E_div_ne_zero_generic
import Theorems.hex_d6.hex_12.Thm_Hadamard_General_tprod_pow_weierstrass_E_split_generic
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_d0.hex_a2.Thm_Hadamard_OrderOne_differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_a6.hex_aa.Thm_Hadamard_weierstrass_E_differentiable
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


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
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (ρ : Z.Zero) :
    analyticOrderNatAt (canonicalProductZeroSetMultiplicityRank Z p)
      (Z.z ρ) = Z.mult ρ := by
  classical
  -- Define the two factors as functions of `s`.
  set f₁ : ℂ → ℂ := fun s => weierstrass_E p (s / Z.z ρ) ^ Z.mult ρ with hf₁_def
  set Q : ℂ → ℂ := fun s =>
    ∏' ρ' : {ρ' : Z.Zero // ρ' ≠ ρ},
      weierstrass_E p (s / Z.z ρ'.val) ^ Z.mult ρ'.val with hQ_def
  -- `P = f₁ * Q` as functions.
  have hP_fun_eq :
      canonicalProductZeroSetMultiplicityRank Z p = fun s => f₁ s * Q s := by
    funext s
    rw [hf₁_def, hQ_def]
    exact (canonicalProductZeroSetMultiplicityRank_eq_tprod_pow Z hsum h_z_ne_zero s).trans
      (tprod_pow_weierstrass_E_split_generic
        (z := Z.z) (m := Z.mult) (p := p) h_z_ne_zero hsum ρ s)
  -- `f₁` is analytic at `Z.z ρ`.
  have hf₁_diff : Differentiable ℂ f₁ := by
    simp only [hf₁_def]
    exact ((weierstrass_E_differentiable p).comp (by fun_prop)).pow _
  have hf₁_analytic : AnalyticAt ℂ f₁ (Z.z ρ) := hf₁_diff.analyticAt _
  -- `f₁` has analytic order `Z.mult ρ` at `Z.z ρ`.
  have hf₁_order : analyticOrderNatAt f₁ (Z.z ρ) = Z.mult ρ := by
    have hbase :
        analyticOrderNatAt (fun s : ℂ => weierstrass_E p (s / Z.z ρ)) (Z.z ρ) = 1 :=
      analyticOrderNatAt_weierstrass_E_div (p := p) (h_z_ne_zero ρ)
    -- f₁ = (s ↦ E_p(s/Z.z ρ)) ^ (Z.mult ρ) as Pi-power.
    have hf₁_eq :
        f₁ = (fun s : ℂ => weierstrass_E p (s / Z.z ρ)) ^ Z.mult ρ := by
      funext s; simp [hf₁_def, Pi.pow_apply]
    have hg_an : AnalyticAt ℂ (fun s : ℂ => weierstrass_E p (s / Z.z ρ)) (Z.z ρ) :=
      ((weierstrass_E_differentiable p).comp (by fun_prop)).analyticAt _
    rw [hf₁_eq, analyticOrderNatAt_pow hg_an, hbase]
    simp
  -- `Q(Z.z ρ) ≠ 0` (complementary product is nonzero).
  have hQ_ne : Q (Z.z ρ) ≠ 0 := by
    simp only [hQ_def]
    exact tprod_pow_weierstrass_E_div_ne_zero_generic
      (z := fun ρ' : {ρ' : Z.Zero // ρ' ≠ ρ} => Z.z ρ'.val)
      (m := fun ρ' => Z.mult ρ'.val) (p := p)
      (fun ρ' => h_z_ne_zero ρ'.val)
      (hsum.comp_injective Subtype.val_injective) (Z.z ρ)
      (fun ρ' hEq => ρ'.2 (h_inj hEq).symm)
  -- `Q` is analytic at `Z.z ρ` (from the power-form differentiability on the complement subtype).
  have hQ_analytic : AnalyticAt ℂ Q (Z.z ρ) := by
    change ∃ _, _
    have hz0' : ∀ ρ' : {ρ' : Z.Zero // ρ' ≠ ρ}, Z.z ρ'.val ≠ 0 :=
      fun ρ' => h_z_ne_zero ρ'.val
    have hsum' : Summable (fun ρ' : {ρ' : Z.Zero // ρ' ≠ ρ} =>
        (Z.mult ρ'.val : ℝ) / ‖Z.z ρ'.val‖ ^ (p + 1)) :=
      hsum.comp_injective Subtype.val_injective
    -- The complement sigma product is entire by the library lemma.
    have hsum_sigma :=
      summable_sigma_inv_norm_pow_generic
        (z := fun ρ' : {ρ' : Z.Zero // ρ' ≠ ρ} => Z.z ρ'.val)
        (m := fun ρ' => Z.mult ρ'.val) (p := p) hsum'
    -- `Q s = (complement sigma tprod) s` via the conversion lemma.
    -- Use `congr` to show `Q.analyticAt` from the sigma form's `.analyticAt`.
    have hQ_sigma_diff :
        Differentiable ℂ (fun s : ℂ =>
          ∏' j : Σ i : {i : Z.Zero // i ≠ ρ}, Fin (Z.mult i.val),
            weierstrass_E p (s / Z.z j.1.val)) :=
      Hadamard.OrderOne.differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
        (z := fun j : Σ i : {i : Z.Zero // i ≠ ρ}, Fin (Z.mult i.val) => Z.z j.1.val)
        (p := p) (fun j => hz0' j.1) hsum_sigma
    have hQ_eq :
        Q = fun s => ∏' j : Σ i : {i : Z.Zero // i ≠ ρ}, Fin (Z.mult i.val),
          weierstrass_E p (s / Z.z j.1.val) := by
      funext s; rw [hQ_def]
      exact (tprod_sigma_weierstrass_E_eq_tprod_pow_generic
        (z := fun ρ' : {ρ' : Z.Zero // ρ' ≠ ρ} => Z.z ρ'.val)
        (m := fun ρ' => Z.mult ρ'.val) (p := p) hz0' hsum' s).symm
    exact (hQ_eq ▸ hQ_sigma_diff).analyticAt _
  -- Combine via `analyticOrderNatAt_mul`.
  have hQ_order : analyticOrderNatAt Q (Z.z ρ) = 0 := by
    simp only [analyticOrderNatAt]
    rw [hQ_analytic.analyticOrderAt_eq_zero.mpr hQ_ne]; rfl
  have hf₁_order_ne_top : analyticOrderAt f₁ (Z.z ρ) ≠ ⊤ := by
    intro htop
    have h0 : analyticOrderNatAt f₁ (Z.z ρ) = 0 := by
      simp only [analyticOrderNatAt, htop]; rfl
    rw [hf₁_order] at h0
    exact (Nat.pos_iff_ne_zero.mp (Z.mult_pos ρ)) h0
  have hQ_order_ne_top : analyticOrderAt Q (Z.z ρ) ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro hev
    exact hQ_ne hev.self_of_nhds
  rw [hP_fun_eq, show (fun s => f₁ s * Q s) = f₁ * Q from rfl,
      analyticOrderNatAt_mul hf₁_analytic hQ_analytic hf₁_order_ne_top hQ_order_ne_top,
      hf₁_order, hQ_order, Nat.add_zero]
end Hadamard.General
