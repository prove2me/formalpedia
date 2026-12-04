-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.exists_weight_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:19:11.531365+00:00
-- url     : https://prove2.me/submissions/9988d286-8446-4fce-950d-6b53e5bbbb84

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
import Theorems.hex_c0.hex_64.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_mem_bot
import Theorems.hex_18.hex_7f.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_eq_zero_deriv
import Theorems.hex_ed.hex_68.Thm_GroundTheory_Automorphic_ArchWhittaker_Lop_mem
import Theorems.hex_66.hex_3b.Thm_GroundTheory_Automorphic_ArchWhittaker_Rop_mem
import Theorems.hex_e2.hex_d1.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_Lop
import Theorems.hex_a8.hex_70.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_eq_zero_of_Lop
import Theorems.hex_a9.hex_ce.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_eq_zero_of_Rop
import Theorems.hex_50.hex_61.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_smul
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_30.hex_c9.Thm_GroundTheory_Automorphic_ArchWhittaker_eps_mem_weightSpace
import Theorems.hex_40.hex_54.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_smooth_weight
import Theorems.hex_96.hex_7a.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_wProj_ne_zero
import Theorems.hex_f0.hex_02.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_Rop
import Theorems.hex_92.hex_3f.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_Lop
import Theorems.hex_d4.hex_11.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_map
import Theorems.hex_89.hex_b7.Thm_GroundTheory_Automorphic_ArchWhittaker_map_eps_Lop
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_ec.hex_78.Thm_GroundTheory_Automorphic_ArchWhittaker_wProj_mem
import Theorems.hex_4d.hex_17.Thm_GroundTheory_Automorphic_ArchWhittaker_weightSpace_eq_smul
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_45.hex_b0.Thm_GroundTheory_Automorphic_UnitaryRep_map_injective
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (hσ : σ.IsIrreducible) {ψ : ℝ → ℂ} {θ : ℝ} (hθ : θ ≠ 0)
    (hψ : HasDerivAt ψ (I * θ) 0) :
    ∃ (j : ℤ) (v v' : H), IsSm σ v ∧ v ∈ weightSpace σ j ∧ v ≠ 0 ∧
      IsSm σ v' ∧ v' ∈ weightSpace σ (-j) ∧ v' ≠ 0 ∧
      ∀ l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ, hGL2.IsSmoothContinuous (πσ σ) l →
        IsWhit σ ψ l → (∀ t, Wt σ l v t = 0) → ∀ t, Wt σ l v' t = 0 := by
  have := hσ.1
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  obtain ⟨j₁, hj₁⟩ := exists_wProj_ne_zero σ hx
  have hP : ∃ n : ℕ, ∃ j : ℤ, j.natAbs = n ∧ weightSpace σ j ≠ ⊥ :=
    ⟨j₁.natAbs, j₁, rfl, fun h => hj₁ (eq_zero_of_mem_bot h (wProj_mem σ j₁ x))⟩
  classical
  set n₀ := Nat.find hP with hn₀
  obtain ⟨j, hjn, hj⟩ := Nat.find_spec hP
  rw [← hn₀] at hjn
  have hmin : ∀ k : ℤ, k.natAbs < n₀ → weightSpace σ k = ⊥ := by
    intro k hk
    by_contra hne
    exact Nat.find_min hP hk ⟨k, rfl, hne⟩

  have hn₀ne : weightSpace σ (n₀ : ℤ) ≠ ⊥ := by
    rcases Int.natAbs_eq j with hj' | hj'
    · rw [← hjn, ← hj']; exact hj
    · obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hj
      rw [Submodule.ne_bot_iff]
      refine ⟨σ eps y, ?_, fun h => hy0 (σ.map_injective eps (by rw [h, map_zero]))⟩
      have := eps_mem_weightSpace σ hy
      rwa [hj', neg_neg, hjn] at this
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hn₀ne
  obtain ⟨v, hv, hv0, hvs⟩ := exists_smooth_weight σ hy hy0
  set v' := σ eps v with hv'def
  have hv'k : v' ∈ weightSpace σ (-(n₀ : ℤ)) := eps_mem_weightSpace σ hv
  have hv's : IsSm σ v' := isSm_map σ hvs eps
  have hv'0 : v' ≠ 0 := fun h => hv0 (σ.map_injective eps (by rw [← hv'def, h, map_zero]))

  have lowest : Lop σ v = 0 → ∃ (j : ℤ) (v v' : H), IsSm σ v ∧ v ∈ weightSpace σ j ∧ v ≠ 0 ∧
      IsSm σ v' ∧ v' ∈ weightSpace σ (-j) ∧ v' ≠ 0 ∧
      ∀ l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ, hGL2.IsSmoothContinuous (πσ σ) l →
        IsWhit σ ψ l → (∀ t, Wt σ l v t = 0) → ∀ t, Wt σ l v' t = 0 := by
    intro hL
    have hR : Rop σ v' = 0 := by rw [hv'def, ← map_eps_Lop hvs, hL, map_zero]
    rcases lt_or_gt_of_ne hθ with hneg | hpos
    · refine ⟨-(n₀ : ℤ), v', v, hv's, hv'k, hv'0, hvs, by rwa [neg_neg], hv0, fun l hl hW _ => ?_⟩
      exact Wt_eq_zero_of_Lop hl hneg hψ hW hvs hv hL
    · exact ⟨n₀, v, v', hvs, hv, hv0, hv's, hv'k, hv'0, fun l hl hW _ =>
        Wt_eq_zero_of_Rop hl hpos hψ hW hv's hv'k hR⟩
  rcases Nat.lt_or_ge n₀ 2 with hlt | hge
  · interval_cases hn : n₀
    ·
      refine ⟨0, v, v', hvs, by simpa using hv, hv0, hv's, by simpa using hv'k, hv'0,
        fun l hl hW h0 t => ?_⟩
      obtain ⟨c, hc⟩ := weightSpace_eq_smul σ hσ hv hv0 (by simpa using hv'k)
      rw [hc, Wt_smul hvs, h0, mul_zero]
    ·
      have hLv : Lop σ v ∈ weightSpace σ (-1) := by
        have := Lop_mem hvs hv; norm_num at this; exact this
      have hRv' : Rop σ v' ∈ weightSpace σ 1 := by
        have := Rop_mem hv's hv'k; norm_num at this; exact this
      have hv1 : v ∈ weightSpace σ 1 := by simpa using hv
      have hv'1 : v' ∈ weightSpace σ (-1) := by simpa using hv'k
      by_cases hR : Rop σ v' = 0
      · apply lowest
        obtain ⟨c, hc⟩ := weightSpace_eq_smul σ hσ hv'1 hv'0 hLv
        have hin : ⟪v', Lop σ v⟫_ℂ = 0 := by
          have := inner_Rop hv's hvs
          rw [hR, inner_zero_left] at this
          linear_combination this
        rw [hc, inner_smul_right] at hin
        have hc0 : c = 0 := (mul_eq_zero.1 hin).resolve_right (inner_self_ne_zero.2 hv'0)
        rw [hc, hc0, zero_smul]
      · have hLv0 : Lop σ v ≠ 0 := by
          intro hL
          apply hR
          obtain ⟨c, hc⟩ := weightSpace_eq_smul σ hσ hv1 hv0 hRv'
          have hin : ⟪Rop σ v', v⟫_ℂ = 0 := by
            rw [inner_Rop hv's hvs, hL, inner_zero_right, neg_zero]
          rw [hc, inner_smul_left] at hin
          have hc0 : c = 0 := by
            have := (mul_eq_zero.1 hin).resolve_right (inner_self_ne_zero.2 hv0)
            simpa using this
          rw [hc, hc0, zero_smul]
        obtain ⟨c, hc⟩ := weightSpace_eq_smul σ hσ hLv hLv0 hv'1
        refine ⟨1, v, v', hvs, hv1, hv0, hv's, hv'1, hv'0, fun l hl hW h0 t => ?_⟩
        have hpsi : HasDerivAt ψ (I * θ) 0 := hψ
        rw [hc, Wt_smul (isSm_Lop hvs), Wt_Lop hl hpsi hW hvs hv1, Wt_eq_zero_deriv hl hvs h0, h0]
        ring
  ·
    apply lowest
    have hLv := Lop_mem hvs hv
    have hbot : weightSpace σ ((n₀ : ℤ) - 2) = ⊥ := hmin _ (by omega)
    exact eq_zero_of_mem_bot hbot hLv
end GroundTheory.Automorphic.ArchWhittaker
