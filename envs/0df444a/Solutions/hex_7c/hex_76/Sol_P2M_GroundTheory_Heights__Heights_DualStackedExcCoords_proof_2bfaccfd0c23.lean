-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcCoords_proof_2bfaccfd0c23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:42.971564+00:00
-- url     : https://prove2.me/submissions/89373c24-3cdc-4df1-bbcd-36cd264f10dc

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
import Theorems.hex_74.hex_54.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_ann_0ca7d8c8cc60
import Theorems.hex_bf.hex_62.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_ann_isMaximal_1dd394830103
import Theorems.hex_79.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_dual_of_mem_ann_a09999e6b78a
import Theorems.hex_65.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mul_not_mem_e4eb2a186365
import Theorems.hex_98.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_coe_intAt_ce57f0f16304
import Theorems.hex_41.hex_80.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_redAt_apply_18e5266f7a7c
import Theorems.hex_1f.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_basis_ne_ed19a550c38e
import Theorems.hex_1c.hex_33.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_forall_mem_of_04be19a47b31
import Theorems.hex_c4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_span_of_forall_e663c42c5e53
import Theorems.hex_20.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_KLinesIdealLatticeFG_fg_3ea39c9fb6fe
import Theorems.hex_71.hex_99.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
import Theorems.hex_e8.hex_59.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dual_of_5d985e4317e8
import Theorems.hex_a4.hex_70.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_exists_mem_not_mem_f0a55571a1ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open StackedExceptionalCoordinates
namespace GroundTheory.Heights₂.Heights
namespace DualStackedExcCoords
theorem _root_.solution : DualStackedExcCoords.Statement := by
  intro K _ _ i F F' T _ _ b b' a _ hlt hcov _
  have hle := hlt.le
  obtain ⟨y₀, hyF, hy⟩ := SetLike.exists_of_lt hlt
  have hmax : (ann F'.lattice y₀).IsMaximal := ann_isMaximal hle hcov hyF hy
  set 𝔪 := ann F'.lattice y₀ with h𝔪
  have hbot : 𝔪 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)
  obtain ⟨π, hπ, hπ2⟩ : ∃ π ∈ 𝔪, π ∉ 𝔪 ^ 2 := by
    simpa using Ideal.exists_mem_pow_notMem_pow_succ 𝔪 hbot hmax.ne_top 1
  have hπ0 : π ≠ 0 := fun h => hπ2 (h ▸ zero_mem _)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp F'.fg
  have hgF' : ∀ j, g j ∈ F'.lattice := fun j => by
    rw [← hg]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hgF : ∀ j, g j ∈ F.lattice := fun j => hle (hgF' j)
  obtain ⟨φc, hc, hc'⟩ := StackedExceptionalResidueExists.exists_mem_not_mem hlt
  have hu : φc ⬝ᵥ y₀ ∉ (algebraMap (𝓞 K) K).range := fun h => hc' (mem_dual_of hle hcov hyF hy hc h)
  have hint : ∀ μ ∈ 𝔪, algebraMap (𝓞 K) K μ * (φc ⬝ᵥ y₀) ∈ (algebraMap (𝓞 K) K).range := by
    intro μ hμ
    have h1 := hc _ (mem_ann.mp hμ)
    rwa [← algebraMap_smul K μ y₀, dotProduct_smul, smul_eq_mul] at h1
  have hkey := mul_not_mem hmax hπ hπ2 hint hu
  have hπy : algebraMap (𝓞 K) K π • y₀ ∈ F'.lattice := by
    rw [algebraMap_smul]
    exact mem_ann.mp hπ
  let _ : Field (𝓞 K ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hρ : ∀ c : 𝓞 K, Ideal.Quotient.mk 𝔪 c = 0 ↔ c ∈ 𝔪 := fun c => Ideal.Quotient.eq_zero_iff_mem
  have h10 : ∀ c : 𝓞 K, Ideal.Quotient.mk 𝔪 c = 0 → ∀ φ ∈ dualLattice F',
      algebraMap (𝓞 K) K c • φ ∈ dualLattice F :=
    fun c hc0 φ hφ => smul_mem_dual_of_mem_ann hle hcov hyF hy ((hρ c).mp hc0) hφ
  refine ⟨𝓞 K ⧸ 𝔪, inferInstance, Ideal.Quotient.mk 𝔪, π, y₀, m, g,
    fun t => redAt F' (Ideal.Quotient.mk 𝔪) _ hπy (b' t),
    fun t => (Fin.cons (redAt F (Ideal.Quotient.mk 𝔪) y₀ hyF (b t))
      (fun j => redAt F (Ideal.Quotient.mk 𝔪) (g j) (hgF j) (b t)) : Fin (m + 1) → 𝓞 K ⧸ 𝔪),
    Ideal.Quotient.mk_surjective, (hρ π).mpr hπ, hyF, hgF',
    fun t => ⟨_, coe_intAt F' _ hπy (b' t), rfl⟩, fun t => ⟨_, coe_intAt F y₀ hyF (b t), by simp [redAt_apply]⟩,
    fun t j => ⟨_, coe_intAt F (g j) (hgF j) (b t), by simp [redAt_apply]⟩, ?_, ?_, h10, ?_, ?_⟩
  ·
    refine exists_basis_ne b' _ (φ := ⟨φc, hc⟩) ?_
    rw [redAt_apply, Ne, hρ]
    refine hkey _ ?_
    rw [coe_intAt, dotProduct_smul, smul_eq_mul]
  ·
    obtain ⟨t, ht⟩ := exists_basis_ne b (redAt F (Ideal.Quotient.mk 𝔪) y₀ hyF)
      (φ := ⟨algebraMap (𝓞 K) K π • φc, h10 π ((hρ π).mpr hπ) φc hc⟩) (by
        rw [redAt_apply, Ne, hρ]
        refine hkey _ ?_
        rw [coe_intAt, smul_dotProduct, smul_eq_mul])
    exact ⟨t, by simpa using ht⟩
  ·
    intro φ hφ c hcdef hc0
    obtain ⟨l, hl⟩ := exists_sub_mem_dual hlt hcov hc hc' hφ
    obtain ⟨s, hs⟩ := hl y₀ hyF
    obtain ⟨c₀, hc₀⟩ := hc _ hπy
    have hc₀𝔪 : c₀ ∉ 𝔪 := hkey c₀ (by rw [hc₀, dotProduct_smul, smul_eq_mul])
    have hsum : c = π * s + l * c₀ := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_add, map_mul, map_mul, hs, hc₀, hcdef]
      simp only [dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    have hl𝔪 : l ∈ 𝔪 := by
      have h1 : l * c₀ ∈ 𝔪 := by
        have h2 : l * c₀ = c - π * s := by rw [hsum]; ring
        rw [h2]
        exact sub_mem ((hρ c).mp hc0) (𝔪.mul_mem_right s hπ)
      exact (hmax.isPrime.mem_or_mem h1).resolve_right hc₀𝔪
    have h1 := add_mem hl (h10 l ((hρ l).mpr hl𝔪) φc hc)
    rwa [sub_add_cancel] at h1
  ·
    intro φ hφ h0 hj
    exact mem_span_of_forall hπ0 hB (forall_mem_of hle hcov hyF hy hg 𝔪 hφ
      (fun c hc1 => (hρ c).mp (h0 c hc1)) (fun j c hc1 => (hρ c).mp (hj j c hc1)))
end DualStackedExcCoords
end GroundTheory.Heights₂.Heights
