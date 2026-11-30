-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:45.085321+00:00
-- url     : https://prove2.me/submissions/0ef7e134-904f-42ed-a217-e04eb0b880b9

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35
import Theorems.hex_e8.hex_59.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dual_of_5d985e4317e8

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution {F F' : HermLattice K i} (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {φc φ : Fin i → K} (hc : φc ∈ dualLattice F') (hc' : φc ∉ dualLattice F) (hφ : φ ∈ dualLattice F') :
    ∃ l : 𝓞 K, φ - (algebraMap (𝓞 K) K l) • φc ∈ dualLattice F := by
  obtain ⟨y, hyF, hy⟩ := SetLike.exists_of_lt hlt
  have hle := hlt.le
  let 𝔪 : Ideal (𝓞 K) := Submodule.comap (LinearMap.toSpanSingleton (𝓞 K) (Fin i → K) y) F'.lattice
  have hmem : ∀ μ : 𝓞 K, μ ∈ 𝔪 ↔ μ • y ∈ F'.lattice := fun μ => Iff.rfl
  have hunit : ∀ μ : 𝓞 K, μ ∉ 𝔪 → ∃ ν : 𝓞 K, 1 - ν * μ ∈ 𝔪 := by
    intro μ hμ
    obtain ⟨z, hz, ν, hzν⟩ := exists_decomp (F := F) (F' := F') hle hcov (F.lattice.smul_mem μ hyF)
      ((hmem μ).not.mp hμ) hyF
    refine ⟨ν, (hmem _).mpr ?_⟩
    rw [sub_smul, one_smul, mul_smul, sub_eq_of_eq_add hzν]
    exact hz
  have hbot : 𝔪 ≠ ⊥ := by
    intro h
    apply NumberField.RingOfIntegers.not_isField K
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {μ} hμ => ?_⟩
    obtain ⟨ν, hν⟩ := hunit μ (by rw [h, Ideal.mem_bot]; exact hμ)
    rw [h, Ideal.mem_bot, sub_eq_zero] at hν
    exact ⟨ν, by rw [mul_comm]; exact hν.symm⟩
  have hint𝔪 : ∀ {ψ : Fin i → K}, ψ ∈ dualLattice F' → ∀ m ∈ 𝔪,
      algebraMap (𝓞 K) K m * (ψ ⬝ᵥ y) ∈ (algebraMap (𝓞 K) K).range := by
    intro ψ hψ m hm
    have := hψ _ ((hmem m).mp hm)
    rwa [dotProduct_smul, Algebra.smul_def] at this
  have hu : φc ⬝ᵥ y ∉ (algebraMap (𝓞 K) K).range := fun h => hc' (mem_dual_of hle hcov hyF hy hc h)
  have hex : ∃ m ∈ 𝔪, ∃ β : 𝓞 K, algebraMap (𝓞 K) K m * (φc ⬝ᵥ y) = algebraMap (𝓞 K) K β ∧ β ∉ 𝔪 := by
    by_contra hcon
    push Not at hcon
    let M : Submodule (𝓞 K) K := Submodule.map (Algebra.linearMap (𝓞 K) K) 𝔪
    have hint : IsIntegral (𝓞 K) (φc ⬝ᵥ y) := by
      refine isIntegral_of_smul_mem_submodule M ?_ ?_ (φc ⬝ᵥ y) ?_
      · rw [Submodule.ne_bot_iff]
        obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        refine ⟨_, ⟨m, hm, rfl⟩, ?_⟩
        simpa using hm0
      · exact Submodule.FG.map _ (IsNoetherian.noetherian _)
      · rintro _ ⟨m, hm, rfl⟩
        obtain ⟨β, hβ⟩ := hint𝔪 hc m hm
        refine ⟨β, hcon m hm β hβ.symm, ?_⟩
        rw [Algebra.linearMap_apply, hβ, smul_eq_mul, mul_comm]
        rfl
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    exact hu ⟨w, hw⟩
  obtain ⟨m₁, hm₁, β, hβ, hβ𝔪⟩ := hex
  obtain ⟨ν, hν⟩ := hunit β hβ𝔪
  obtain ⟨r₀, hr₀⟩ := hint𝔪 hφ _ hν
  obtain ⟨r₁, hr₁⟩ := hint𝔪 hφ _ (𝔪.mul_mem_left ν hm₁)
  refine ⟨r₁, mem_dual_of hle hcov hyF hy (sub_mem hφ (smul_mem_dual F' r₁ hc)) ⟨r₀, ?_⟩⟩
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [map_sub, map_one, map_mul] at hβ hr₀ hr₁ ⊢
  linear_combination hr₀ + (φc ⬝ᵥ y) * hr₁ + (algebraMap (𝓞 K) K ν * (φ ⬝ᵥ y)) * hβ
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
