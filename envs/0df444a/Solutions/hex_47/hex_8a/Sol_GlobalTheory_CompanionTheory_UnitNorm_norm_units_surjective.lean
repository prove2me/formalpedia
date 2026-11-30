-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.norm_units_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:36:37.602121+00:00
-- url     : https://prove2.me/submissions/fba8d89e-76f0-495b-893f-d362bca94724

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_30.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneAddJacobsonTensorStatement
import Definitions.hex_26.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFiniteAlgebraJacobsonRadicalStatement
import Definitions.hex_eb.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModuleAdicCompleteStatement
import Definitions.hex_90.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorIdealMapInjectiveStatement
import Definitions.hex_d3.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapCongruenceStatement
import Definitions.hex_76.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicAlgebraHilbertNinetyStatement
import Definitions.hex_2d.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapThirdProperty
import Theorems.hex_8d.hex_87.Thm_GlobalTheory_CompanionTheory_UnitNorm_map_inc_map
import Theorems.hex_6d.hex_8f.Thm_GlobalTheory_CompanionTheory_UnitNorm_nrm_sub_mem
import Theorems.hex_23.hex_1c.Thm_GlobalTheory_CompanionTheory_UnitNorm_step
import Theorems.hex_ad.hex_22.Thm_GlobalTheory_T_cyclic_algebra_hilbert_ninety
import Theorems.hex_70.hex_67.Thm_GlobalTheory_T_finite_module_adic_complete
import Theorems.hex_77.hex_c5.Thm_GlobalTheory_T_isUnit_one_add_jacobson_tensor
import Theorems.hex_29.hex_b6.Thm_GlobalTheory_T_local_finite_algebra_jacobson_radical
import Theorems.hex_7a.hex_fc.Thm_GlobalTheory_T_norm_map_congruence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
noncomputable section
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.N1 → PositivityTheory.Rg.Tf.Loc.N2 → PositivityTheory.Rg.Tf.Loc.N3 := by
  intro hInt hConj
  unfold PositivityTheory.Rg.Tf.Loc.N3
  intro O O' R _ _ _ _ _ _ _ _ _ _ _ _ ℓ τ hℓ hτ hfix hbasis r
  by_cases hO' : Nontrivial O'
  swap
  · haveI : Subsingleton O' := not_nontrivial_iff_subsingleton.mp hO'
    have h1 : (1 : O' ⊗[O] R) = 0 := by
      calc (1 : O' ⊗[O] R) = (1 : O') ⊗ₜ[O] (1 : R) := Algebra.TensorProduct.one_def
        _ = (0 : O') ⊗ₜ[O] (1 : R) := by rw [Subsingleton.elim (1 : O') 0]
        _ = 0 := by rw [TensorProduct.zero_tmul]
    haveI : Subsingleton (O' ⊗[O] R) := subsingleton_of_zero_eq_one h1.symm
    exact ⟨1, Subsingleton.elim _ _⟩
  haveI := hO'
  obtain ⟨hfixS, a, ha1, hcong⟩ := hConj O O' R ℓ τ hℓ hτ hfix hbasis
  obtain ⟨hle, N, hN⟩ := GlobalTheory.T.local_finite_algebra_jacobson_radical O R
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal O) (O' ⊗[O] R) :=
    GlobalTheory.T.finite_module_adic_complete O (O' ⊗[O] R)
  obtain ⟨P₁, hP₁⟩ :=
    GlobalTheory.T.cyclic_algebra_hilbert_ninety hInt O O' R ℓ τ hℓ hτ hfix hbasis ⟨a, ha1⟩ r
  have h2 : ∀ k : ℕ, Ideal.map (GlobalTheory.CompanionTheory.UnitNorm.inc : R →ₐ[O] O' ⊗[O] R) ((⊥ : Ideal R).jacobson ^ (N * k + 1)) ≤
      Ideal.map (algebraMap O (O' ⊗[O] R)) (IsLocalRing.maximalIdeal O ^ k) := by
    intro k
    rw [← GlobalTheory.CompanionTheory.UnitNorm.map_inc_map]
    refine Ideal.map_mono ?_
    rw [Ideal.map_pow]
    exact le_trans (Ideal.pow_le_pow_right (Nat.le_succ _))
      (by rw [pow_mul]; exact Ideal.pow_right_mono hN k)
  have h3 : Ideal.map (algebraMap O (O' ⊗[O] R)) (IsLocalRing.maximalIdeal O) ≤
      Ideal.map (GlobalTheory.CompanionTheory.UnitNorm.inc : R →ₐ[O] O' ⊗[O] R) ((⊥ : Ideal R).jacobson ^ 1) := by
    rw [← GlobalTheory.CompanionTheory.UnitNorm.map_inc_map, pow_one]
    exact Ideal.map_mono hle
  have h4 : ∀ x ∈ Ideal.map (GlobalTheory.CompanionTheory.UnitNorm.inc : R →ₐ[O] O' ⊗[O] R) ((⊥ : Ideal R).jacobson ^ 1),
      IsUnit (1 + x) := fun x hx =>
    GlobalTheory.T.isUnit_one_add_jacobson_tensor O O' R x (by rwa [pow_one] at hx)
  have h6 : (GlobalTheory.CompanionTheory.UnitNorm.inc : R →ₐ[O] O' ⊗[O] R) (r : R) - GlobalTheory.CompanionTheory.UnitNorm.nrm ℓ τ (P₁ : O' ⊗[O] R) ∈
      Ideal.map (GlobalTheory.CompanionTheory.UnitNorm.inc : R →ₐ[O] O' ⊗[O] R) ((⊥ : Ideal R).jacobson ^ 1) := by
    rw [pow_one, ← neg_sub]
    exact neg_mem hP₁
  obtain ⟨L, hL⟩ := GlobalTheory.T.norm_map_congruence O (O' ⊗[O] R)
    (IsLocalRing.maximalIdeal O)
    (fun m => Ideal.map (GlobalTheory.CompanionTheory.UnitNorm.inc : R →ₐ[O] O' ⊗[O] R) ((⊥ : Ideal R).jacobson ^ m)) N
    (GlobalTheory.CompanionTheory.UnitNorm.nrm ℓ τ) ((GlobalTheory.CompanionTheory.UnitNorm.inc : R →ₐ[O] O' ⊗[O] R) (r : R)) P₁
    (fun m => Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ m))) h2 h3 h4
    (fun k x y hxy => GlobalTheory.CompanionTheory.UnitNorm.nrm_sub_mem ℓ τ _ hxy) h6
    (fun m hm P hP => GlobalTheory.CompanionTheory.UnitNorm.step hℓ hτ hfixS a hcong (r : R) m hm P hP)
  exact ⟨L, hL⟩
end GlobalTheory.CompanionTheory.UnitNorm
