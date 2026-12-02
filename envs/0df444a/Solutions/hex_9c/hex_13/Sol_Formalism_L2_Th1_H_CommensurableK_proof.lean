-- Prove2me | solution 1 for Formalism.L2.Th1.H.CommensurableK_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:04.457954+00:00
-- url     : https://prove2.me/submissions/a5f066eb-ff8a-4e20-8822-779178d25ad2

import Definitions.hex_3c.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CommensurableK
import Definitions.hex_83.hex_ef.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RatFourSquares
import Definitions.hex_5c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_ScalePairMulMulEq
import Definitions.hex_04.hex_09.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexEqAbsDetReal
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_67.hex_a4.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexNeZeroOfNsmulMem
import Theorems.hex_ba.hex_06.Thm_Formalism_L2_Th1_H_relIndex_ne_zero_of_bound
import Theorems.hex_dd.hex_20.Thm_Formalism_L2_Th1_H_stdLat_finite
import Theorems.hex_8c.hex_0d.Thm_Formalism_L2_Th1_H_mem_stdLat_fin_four_prod_iff_mem_pow4
import Theorems.hex_3b.hex_a4.Thm_Formalism_L2_Th1_H_entries_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.Th1.H
section Index
variable {V : Type*} [AddCommGroup V]
end Index
section Lattice
end Lattice
private theorem exists_pos_nsmul_mem_of_relIndex_ne_zero {W : Type*} [AddCommGroup W] (H K : AddSubgroup W)
    (h : H.relIndex K ≠ 0) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ K, N • x ∈ H := by
  refine ⟨H.relIndex K, Nat.pos_of_ne_zero h, fun x hx => ?_⟩
  have hmem := AddSubgroup.nsmul_index_mem (H.addSubgroupOf K) ⟨x, hx⟩
  show (H.addSubgroupOf K).index • x ∈ H
  simpa [AddSubgroup.mem_addSubgroupOf] using hmem
end Formalism.L2.Th1.H
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : CommensurableK := by
  intro a b d ha hd lam hlam n _ _ Λ h1 h2 g hg hg'
  unfold relIdx at *
  obtain ⟨N₁, hN₁, hΛ₁⟩ := exists_pos_nsmul_mem_of_relIndex_ne_zero _ _ h1
  obtain ⟨N₂, hN₂, hΛ₂⟩ := exists_pos_nsmul_mem_of_relIndex_ne_zero _ _ h2
  obtain ⟨N₃, hN₃, hg3⟩ := entries_bound a b d ha hd lam hlam (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) hg
  obtain ⟨N₄, hN₄, hg4⟩ :=
    entries_bound a b d ha hd lam hlam (g.symm : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) hg'
  haveI := stdLat_finite (cmL a b d ha hd lam hlam) (Fin 4 × n)
  have hp1 : ∀ x ∈ pow4 Λ, N₁ • x ∈ stdLat (cmL a b d ha hd lam hlam) (Fin 4 × n) := by
    intro x hx
    have hx' : ∀ i, slice i x ∈ Λ := hx
    rw [mem_stdLat_fin_four_prod_iff_mem_pow4]
    show ∀ i, slice i (N₁ • x) ∈ stdLat (cmL a b d ha hd lam hlam) n
    intro i
    exact hΛ₁ _ (hx' i)
  have hp2 : ∀ x ∈ stdLat (cmL a b d ha hd lam hlam) (Fin 4 × n), N₂ • x ∈ pow4 Λ := by
    intro x hx
    rw [mem_stdLat_fin_four_prod_iff_mem_pow4] at hx
    have hx' : ∀ i, slice i x ∈ stdLat (cmL a b d ha hd lam hlam) n := hx
    show ∀ i, slice i (N₂ • x) ∈ Λ
    intro i
    exact hΛ₂ _ (hx' i)
  constructor
  · refine relIndex_ne_zero_of_bound _ _ (stdLat (cmL a b d ha hd lam hlam) (Fin 4 × n)) (N₃ * N₁) 1
      (Nat.mul_pos hN₃ hN₁) one_pos ?_ (fun x hx => by simpa using hx)
    intro y hy
    rw [imgLat, AddSubgroup.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mul_smul]
    have := hg3 _ (hp1 x hx)
    rw [map_nsmul] at this
    exact this
  · refine relIndex_ne_zero_of_bound _ _ (stdLat (cmL a b d ha hd lam hlam) (Fin 4 × n)) 1 (N₂ * N₄)
      one_pos (Nat.mul_pos hN₂ hN₄) (fun x hx => by simpa using hx) ?_
    intro z hz
    rw [imgLat, AddSubgroup.mem_map]
    refine ⟨(N₂ * N₄) • g.symm z, ?_, ?_⟩
    · rw [mul_smul]
      exact hp2 _ (hg4 z hz)
    · rw [LinearMap.toAddMonoidHom_coe, map_nsmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
end Formalism.L2.Th1.H
