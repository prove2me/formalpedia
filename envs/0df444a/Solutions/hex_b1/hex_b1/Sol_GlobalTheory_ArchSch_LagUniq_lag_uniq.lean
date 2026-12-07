-- Prove2me | solution 1 for GlobalTheory.ArchSch.LagUniq.lag_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:11.102278+00:00
-- url     : https://prove2.me/submissions/553b8ba2-c2c0-479f-942a-261eb9a138c6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_4a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrictStatement
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantSchwartzUniqueStatement
import Definitions.hex_9b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspaceStatement
import Definitions.hex_f2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianTemperateGrowthStatement
import Definitions.hex_8e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFunctionalUnique
import Theorems.hex_1c.hex_5a.Thm_GlobalTheory_ArchSch_LagUniq_uniq_of
import Theorems.hex_c1.hex_0f.Thm_GlobalTheory_T_gaussian_temperate_growth
import Theorems.hex_f9.hex_41.Thm_GlobalTheory_T_schwartz_extension_from_subspace
import Theorems.hex_e6.hex_d3.Thm_GlobalTheory_T_translation_invariant_functional_restrict
import Theorems.hex_88.hex_d7.Thm_GlobalTheory_T_translation_invariant_schwartz_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.ArchSch GlobalTheory.ArchSch.LagUniq
namespace GlobalTheory.ArchSch.LagUniq
theorem _root_.solution : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (β : LinearMap.BilinForm ℝ Y),
    β.Nondegenerate → ∀ Λ : Submodule ℝ (Y × Y), (∀ l ∈ Λ, ∀ l' ∈ Λ, β l.1 l'.2 = β l'.1 l.2) →
    (∀ v : Y × Y, (∀ l ∈ Λ, β v.1 l.2 = β l.1 v.2) → v ∈ Λ) → ∀ ℓ ℓ' : SchwartzMap Y ℂ →L[ℂ] ℂ,
    (∀ l ∈ Λ, ∀ f g : SchwartzMap Y ℂ, ⇑g = sch β l.1 l.2 ⇑f → ℓ g = ℓ f) →
    (∀ l ∈ Λ, ∀ f g : SchwartzMap Y ℂ, ⇑g = sch β l.1 l.2 ⇑f → ℓ' g = ℓ' f) → ℓ ≠ 0 → ∃ c : ℂ, ℓ' = c • ℓ :=
  uniq_of GlobalTheory.T.translation_invariant_functional_restrict GlobalTheory.T.translation_invariant_schwartz_unique GlobalTheory.T.schwartz_extension_from_subspace GlobalTheory.T.gaussian_temperate_growth
end GlobalTheory.ArchSch.LagUniq
