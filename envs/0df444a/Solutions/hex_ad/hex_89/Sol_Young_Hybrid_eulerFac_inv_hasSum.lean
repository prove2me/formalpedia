-- Prove2me | solution 1 for Young.Hybrid.eulerFac_inv_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:55:51.978787+00:00
-- url     : https://prove2.me/submissions/648cd56a-20a5-4bfc-be00-0fe87724cdff

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Tools for separating the dual factor (Theorem 1.5, stage E2)

* `eulerFac_inv_eq_tsum`: `E(w)⁻¹ = Σ_{m ∈ ⟨pf M⟩} χ*(m) m^{-w}` (`Re w > 0`), the `d`-expansion of
  the reciprocal Euler factors, by Mathlib's finite Euler product over `factoredNumbers`.
* `tsum_factored_rpow`: `Σ_{m ∈ ⟨s⟩} m^{-σ} = ∏_{p ∈ s} (1 - p^{-σ})⁻¹`.
-/

open Complex Finset

namespace Young.Hybrid



theorem charPowHom_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℂ) (n : ℕ) :
    charPowHom χ w n = χ n * (n : ℂ) ^ (-w) := rfl

theorem norm_charPowHom_prime_lt {q : ℕ} (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re)
    {p : ℕ} (hp : p.Prime) : ‖charPowHom χ w p‖ < 1 := by
  rw [charPowHom_apply, norm_mul, norm_natCast_cpow_of_pos hp.pos, neg_re]
  have h1 : (p : ℝ) ^ (-w.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  calc ‖χ p‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
    _ < 1 := by linarith





end Young.Hybrid



open Complex Finset
open Young
open Young.Hybrid

/-- **The `d`-expansion of the reciprocal Euler factor.** -/
theorem solution {q : ℕ} (M : ℕ) (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun m : Nat.factoredNumbers M.primeFactors ↦ ‖χ m * ((m : ℕ) : ℂ) ^ (-w)‖) ∧
      HasSum (fun m : Nat.factoredNumbers M.primeFactors ↦ χ m * ((m : ℕ) : ℂ) ^ (-w))
        (eulerFac M χ w)⁻¹ := by
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := charPowHom χ w) (fun hp ↦ norm_charPowHom_prime_lt χ hw hp) M.primeFactors
  have hfilt : M.primeFactors.filter Nat.Prime = M.primeFactors :=
    filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  rw [hfilt] at h
  refine ⟨h.1, ?_⟩
  have e : (eulerFac M χ w)⁻¹ = ∏ p ∈ M.primeFactors, (1 - charPowHom χ w p)⁻¹ := by
    unfold eulerFac; rw [prod_inv_distrib]; rfl
  rw [e]
  exact h.2
