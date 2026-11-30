-- Prove2me | solution 1 for norm_sub_smul_apply_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:37.812343+00:00
-- url     : https://prove2.me/submissions/6b51d87e-3c57-4675-aad2-4c28a4c29f78

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d8.hex_e7.Thm_norm_add_sq_of_mem_orthogonal
public import Theorems.hex_f4.hex_d8.Thm_mem_orthogonal_of_eigen

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) {e : ℂ}
    (he : ‖e‖ = 1) {K : Submodule ℂ E} (heig : ∀ k ∈ K, U k = e • k) (z : ℂ) {x₀ x₁ : E}
    (h₀ : x₀ ∈ K) (h₁ : x₁ ∈ Kᗮ) :
    ‖(U - z • 1) (x₀ + x₁)‖ ^ 2 = ‖e - z‖ ^ 2 * ‖x₀‖ ^ 2 + ‖(U - z • 1) x₁‖ ^ 2 := by
  have hsplit : (U - z • 1) (x₀ + x₁) = (e - z) • x₀ + (U - z • 1) x₁ := by
    rw [map_add]
    congr 1
    simp [heig x₀ h₀, sub_smul]
  have ha : (e - z) • x₀ ∈ K := K.smul_mem _ h₀
  have hb : (U - z • 1) x₁ ∈ Kᗮ := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    exact Kᗮ.sub_mem (mem_orthogonal_of_eigen hU he heig h₁) (Kᗮ.smul_mem _ h₁)
  rw [hsplit, norm_add_sq_of_mem_orthogonal ha hb, norm_smul, mul_pow]
