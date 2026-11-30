-- Prove2me | solution 1 for GlobalTheory.LatRankAdd.span_inf_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:28:39.512133+00:00
-- url     : https://prove2.me/submissions/1bca728c-443c-4be7-9356-1f0e9b884224

import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleInto
import Definitions.hex_38.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRankAdditiveExact
import Theorems.hex_20.hex_21.Thm_GlobalTheory_LatRankAdd_exists_smul_mem_of_mem_span
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LatRankAdd
open Module
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.LatRankAdd
theorem _root_.solution {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V']
    [IsScalarTower (𝓞 K) K V'] (q : V →ₗ[K] V') (W : Submodule (𝓞 K) V) :
    Submodule.span K ((W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K) : Submodule (𝓞 K) V) : Set V)
      = Submodule.span K (W : Set V) ⊓ LinearMap.ker q := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨hW, hk⟩
    exact ⟨Submodule.subset_span hW, hk⟩
  · rintro x ⟨hx, hk⟩
    obtain ⟨d, hd, h⟩ := exists_smul_mem_of_mem_span W hx
    have hdK : (algebraMap (𝓞 K) K d) ≠ 0 := by
      simpa using (IsFractionRing.injective (𝓞 K) K).ne hd
    have hmem : d • x ∈ (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K) : Submodule (𝓞 K) V) := by
      refine ⟨h, ?_⟩
      show q (d • x) = 0
      rw [← algebraMap_smul K d x, map_smul]
      have hk' : q x = 0 := hk
      rw [hk', smul_zero]
    have : x = (algebraMap (𝓞 K) K d)⁻¹ • (d • x) := by
      rw [← algebraMap_smul K d x, smul_smul, inv_mul_cancel₀ hdK, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end GlobalTheory.LatRankAdd
