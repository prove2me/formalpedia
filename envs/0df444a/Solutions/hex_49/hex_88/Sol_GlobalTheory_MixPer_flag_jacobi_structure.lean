-- Prove2me | solution 1 for GlobalTheory.MixPer.flag_jacobi_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:20:49.633489+00:00
-- url     : https://prove2.me/submissions/1bb9a771-5dda-47bd-9b11-f8162867519e

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_31.hex_91.Thm_GlobalTheory_MixPer_Decomp_conj_mem
import Theorems.hex_ee.hex_67.Thm_GlobalTheory_MixPer_Decomp_mem_flag_iff
import Theorems.hex_c1.hex_d6.Thm_GlobalTheory_MixPer_Decomp_mem_radX_iff
import Theorems.hex_b6.hex_04.Thm_GlobalTheory_MixPer_Decomp_mem_stabX_iff
import Theorems.hex_1d.hex_65.Thm_GlobalTheory_MixPer_Decomp_mem_jacGrp_iff
import Theorems.hex_a1.hex_a7.Thm_GlobalTheory_MixPer_Decomp_flag_unipotent_mul_embedded_anisotropic_unique
import Theorems.hex_0b.hex_bf.Thm_GlobalTheory_MixPer_Decomp_unique_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer
namespace GlobalTheory.MixPer
theorem _root_.solution : ∀ (D : D7) (S S₀ : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ),
    (∀ n, n ∈ flagN d ↔ ∃ u ∈ UX D ρ, ∃ b c, n = d.levi u * (d.nB b * d.nC c)) ∧
    (∀ n, n ∈ radX d ↔ ∃ b c, n = d.nB b * d.nC c) ∧
    (∀ g, g ∈ stabX d ↔ ∃ n ∈ radX d, ∃ h, g = n * d.emb0 h) ∧
    (∀ g, g ∈ jacGrp d ↔ ∃ n ∈ flagN d, ∃ h, g = n * d.emb0 h) ∧
    (∀ n ∈ flagN d, ∀ h, d.emb0 h * n * (d.emb0 h)⁻¹ ∈ flagN d) ∧
    (∀ n ∈ flagN d, ∀ n' ∈ flagN d, ∀ h h', n * d.emb0 h = n' * d.emb0 h' → n = n' ∧ h = h') ∧
    ∀ u b c u' b' c', d.levi u * (d.nB b * d.nC c) = d.levi u' * (d.nB b' * d.nC c') → u = u' ∧ b = b' ∧ c = c' :=
  fun _ _ _ _ d => ⟨fun _ => Decomp.mem_flag_iff d, fun _ => Decomp.mem_radX_iff d, fun _ => Decomp.mem_stabX_iff d,
    fun _ => Decomp.mem_jacGrp_iff d, fun _ hn h => Decomp.conj_mem d hn h,
    fun _ hn _ hn' _ _ e => Decomp.flag_unipotent_mul_embedded_anisotropic_unique d hn hn' e, fun _ _ _ _ _ _ e => Decomp.unique_levi d e⟩
end GlobalTheory.MixPer
