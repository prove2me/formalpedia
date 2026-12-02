-- Prove2me | solution 1 for GlobalTheory.ThetaLogSum.exists_reps_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:19:21.6411+00:00
-- url     : https://prove2.me/submissions/3a19c9fc-80aa-49a6-a208-3b549cb189f1

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_66.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelTupleSumEqRational
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Definitions.hex_f0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsGeneratorsLattice
import Definitions.hex_a9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogThetaSumInvariantSmooth
import Theorems.hex_e0.hex_4a.Thm_GlobalTheory_ThetaLogSum_gen_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaLogSum
open GlobalTheory.LevelTupleSum
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace GlobalTheory.ThetaLogSum
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin r → E)} (e : (Fin r → E) ≃ₗ[E] (Fin r → E))
    (he : ∀ v, v ∈ Λ ↔ e v ∈ Λ) (𝒯 : Finset (Fin r → Fin r → E)) (h1 : ∀ t ∈ 𝒯, Gen Λ t)
    (h2 : ∀ t, Gen Λ t → ∃! t', t' ∈ 𝒯 ∧ ∀ j, t j - t' j ∈ Λ) :
    ∃ 𝒯' : Finset (Fin r → Fin r → E), (∀ t ∈ 𝒯', Gen Λ t) ∧
      (∀ t, Gen Λ t → ∃! t', t' ∈ 𝒯' ∧ ∀ j, t j - t' j ∈ Λ) ∧
      ∀ f : (Fin r → Fin r → E) → ℝ, ∑ t ∈ 𝒯', f t = ∑ t ∈ 𝒯, f fun j => e (t j) := by
  let ι : (Fin r → Fin r → E) ↪ (Fin r → Fin r → E) :=
    ⟨fun t j => e (t j), fun t t' h => funext fun j => e.injective (congrFun h j)⟩
  refine ⟨𝒯.map ι, fun t ht => ?_, fun t ht => ?_, fun f => Finset.sum_map _ _ _⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    exact gen_map e he (h1 s hs)
  · have he' : ∀ v, v ∈ Λ ↔ e.symm v ∈ Λ := fun v => by
      rw [he (e.symm v), LinearEquiv.apply_symm_apply]
    obtain ⟨s, ⟨hs, hs2⟩, hu⟩ := h2 _ (gen_map e.symm he' ht)
    refine ⟨ι s, ⟨Finset.mem_map_of_mem _ hs, fun j => ?_⟩, ?_⟩
    · have := (he _).1 (hs2 j)
      rwa [map_sub, LinearEquiv.apply_symm_apply] at this
    · rintro _ ⟨ht', h3⟩
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.1 ht'
      rw [hu s' ⟨hs', fun j => ?_⟩]
      rw [he, map_sub, LinearEquiv.apply_symm_apply]
      exact h3 j
end GlobalTheory.ThetaLogSum
