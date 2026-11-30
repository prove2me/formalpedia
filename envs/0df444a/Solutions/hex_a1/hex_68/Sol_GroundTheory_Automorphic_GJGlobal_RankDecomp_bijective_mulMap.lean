-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.RankDecomp.bijective_mulMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:48.418566+00:00
-- url     : https://prove2.me/submissions/8aeb4005-937d-411f-a3e7-4107d18de8f2

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Theorems.hex_46.hex_ff.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_mulVec_mem_U0_iff
import Theorems.hex_2d.hex_32.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_kerM_mul
import Theorems.hex_fb.hex_b4.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_rank_add_finrank_kerM
import Theorems.hex_d2.hex_a7.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_mem_R_iff
import Theorems.hex_02.hex_7f.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_exists_GL_map_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open GroundTheory.Automorphic.GJGlobal.RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
variable {k}
namespace GroundTheory.Automorphic.GJGlobal.RankDecomp
theorem _root_.solution (hk : k ≤ n) {S : Set (GL (Fin n) K)}
    (hS : ∀ γ₀ : GL (Fin n) K, ∃! p : parabolic (K := K) (n := n) k, (p : GL (Fin n) K) * γ₀ ∈ S) :
    Bijective (mulMap k S) := by
  constructor
  · rintro ⟨⟨γ, hγ⟩, ⟨Z, hZ⟩⟩ ⟨⟨γ', hγ'⟩, ⟨Z', hZ'⟩⟩ h
    have hξ : Z * (γ : Matrix (Fin n) (Fin n) K) = Z' * (γ' : Matrix (Fin n) (Fin n) K) :=
      congrArg Subtype.val h
    have hZk := (mem_R_iff hk).1 hZ
    have hZk' := (mem_R_iff hk).1 hZ'
    have hker : ∀ v, (γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ U0 k ↔
        (γ' : Matrix (Fin n) (Fin n) K).mulVec v ∈ U0 k := by
      intro v
      have e1 : (γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ U0 k ↔
          v ∈ kerM (Z * (γ : Matrix (Fin n) (Fin n) K)) := by rw [kerM_mul, hZk]
      have e2 : (γ' : Matrix (Fin n) (Fin n) K).mulVec v ∈ U0 k ↔
          v ∈ kerM (Z' * (γ' : Matrix (Fin n) (Fin n) K)) := by rw [kerM_mul, hZk']
      rw [e1, e2, hξ]
    have hp : γ' * γ⁻¹ ∈ parabolic k := by
      refine ⟨isBlockUpper_iff.2 fun v hv => ?_, isBlockUpper_iff.2 fun v hv => ?_⟩
      · have := (hker (((γ⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec v)).1
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, ← Units.val_mul] at this
        exact this hv
      · have := (hker (((γ'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec v)).2
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, ← Units.val_mul] at this
        rw [mul_inv_rev, inv_inv]
        exact this hv
    obtain ⟨p₀, -, hp₀⟩ := hS γ
    have e1 : (1 : parabolic k) = p₀ := hp₀ 1 (by simpa using hγ)
    have e2 : (⟨γ' * γ⁻¹, hp⟩ : parabolic k) = p₀ := hp₀ _ (by simpa using hγ')
    have h1 : (1 : GL (Fin n) K) = γ' * γ⁻¹ := congrArg Subtype.val (e1.trans e2.symm)
    have hγγ : γ' = γ := mul_inv_eq_one.1 h1.symm
    subst hγγ
    have hZZ : Z = Z' := by
      have := congrArg (· * ((γ'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) hξ
      simpa [Matrix.mul_assoc, ← Units.val_mul] using this
    subst hZZ
    rfl
  · rintro ⟨ξ, hξ⟩
    have hW : finrank K (kerM ξ) = k := by
      have := rank_add_finrank_kerM ξ
      omega
    obtain ⟨δ, hδ⟩ := exists_GL_map_eq hk hW
    obtain ⟨p, hp, -⟩ := hS δ
    refine ⟨(⟨(p : GL (Fin n) K) * δ, hp⟩,
      ⟨ξ * ((((p : GL (Fin n) K) * δ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K),
        (mem_R_iff hk).2 ?_⟩), ?_⟩
    · ext v
      rw [kerM_mul, hδ, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel, one_mul, mulVec_mem_U0_iff (inv_mem p.2)]
    · apply Subtype.ext
      show ξ * ((((p : GL (Fin n) K) * δ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (((p : GL (Fin n) K) * δ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = ξ
      rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
end GroundTheory.Automorphic.GJGlobal.RankDecomp
