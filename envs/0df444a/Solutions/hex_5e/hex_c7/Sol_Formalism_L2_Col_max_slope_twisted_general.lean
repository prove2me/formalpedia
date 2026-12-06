-- Prove2me | solution 1 for Formalism.L2.Col.max_slope_twisted_general
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:28:01.720591+00:00
-- url     : https://prove2.me/submissions/3fcf2109-ce94-49b4-b106-16be0e76941b

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Theorems.hex_65.hex_57.Thm_Formalism_L2_Col_degree_weight_cast_eq
import Theorems.hex_ad.hex_21.Thm_Formalism_L2_Col_max_slope_twisted_lattice
import Theorems.hex_e9.hex_54.Thm_Formalism_L2_Col_monC_pos
import Theorems.hex_a2.hex_56.Thm_Formalism_L2_Col_monomial_weight_lower_bound
import Theorems.hex_0e.hex_c4.Thm_Formalism_L2_Col_natural_weight_cast_eq
import Theorems.hex_d7.hex_a3.Thm_Formalism_L2_Col_neg_log_monomial_constant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
open Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {ι : Type} [Fintype ι]
theorem solution (hS : FockSubNorm) (hC : HwNormBound) {n κ : ℕ} (h : κ + 1 = n) (lam : ι → DomWeight n)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) (g : ι → GL (Fin n) K)
    (hg : ∀ τ, ∀ x ∈ M τ, ∀ a, ((g τ : Matrix (Fin n) (Fin n) K) *ᵥ x) a ∈ (1 : Submodule (𝓞 K) K))
    (hpos : ∀ v τ, 0 < gN K g v τ)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hI0 : I ≠ 0) (hI : (I : Submodule (𝓞 K) K) = twId lam M) :
    (tenH K lam M).muMax ≤
      ∑ τ, ((wt (plus (castW h (lam τ))) : ℝ) * (Real.log ((κ : ℝ) + 1) + (1 / (nPl K : ℝ)) * ∑ v, Real.log (gN K g v τ))
        + ((κ : ℝ) + 1) * (κ : ℝ) / 2 * Real.log ((plus (castW h (lam τ)) 0 : ℝ) + (κ : ℝ) + 1))
      - 2 * Real.log (FractionalIdeal.absNorm I : ℝ) / (Module.finrank ℚ K : ℝ) := by
  subst h
  have h1 := max_slope_twisted_lattice K lam hS M hM g hg hpos I hI0 hI (monC lam) (monC_pos lam) (monomial_weight_lower_bound hC lam)
  rw [neg_log_monomial_constant] at h1
  refine h1.trans (le_of_eq ?_)
  have e : ∀ τ, (((lam τ).natW 0 : ℕ) : ℝ) = (plus (castW rfl (lam τ)) 0 : ℝ) := fun τ => by
    exact_mod_cast natural_weight_cast_eq (lam τ) 0
  simp only [e, degree_weight_cast_eq rfl]
  rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => by ring
