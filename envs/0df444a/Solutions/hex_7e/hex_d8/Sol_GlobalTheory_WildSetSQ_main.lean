-- Prove2me | solution 1 for GlobalTheory.WildSetSQ.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:49.938645+00:00
-- url     : https://prove2.me/submissions/d9038fda-9f9b-4300-b64c-95a3ecb74546

import Mathlib
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSubOneEq
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_fb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalCompatibilityAtTypes
import Theorems.hex_b7.hex_c3.Thm_GlobalTheory_WildSetSQ_chi_wild_over_g
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_WildSetSQ_r_wild_diag
import Theorems.hex_67.hex_35.Thm_GlobalTheory_WildSetSQ_r_wild_over_g

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.WildSetSQ
namespace GlobalTheory.WildSetSQ
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), SumRepresentations.ConclusionG5 D → HG D.nd D.naut i → GoodR D.nd i r → TruncatedSeriesCountingIdentities.TameGeneratorConditions (D := D) i → TameCharacterConditions D i → (∀ w ∈ D.nd.S i, (∃ k, w ∈ placesOver D.host.E (D.host.g k)) → (∀ x, ∃ P, D.naut.ptV i P = some x ∧ D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) (r x)) w = D.naut.lpTw (D.naut.locV i P w) ((1 - (D.R.nV : ℝ)) / 2)) ∧ ∀ P : D.naut.AV i, ∀ σ ∈ wildSet D.nd (D.nd.plOm.1 w), D.naut.inePol (D.naut.locV i P w) σ = (Polynomial.X - 1) ^ D.R.nV) → PairedCharacterCondition.SetSQ i r := by
  intro D i r h32 hHG hr hadm hjc hLG
  refine ⟨fun v hv => ⟨(hadm v hv).1, fun g hg => ?_⟩, fun q hq => (hadm q (Or.inr hq)).2.2.1 hq⟩
  have hvl : v ∉ placesOver D.host.E (D.nd.l i) := D.nd.SQ_l i v hv
  by_cases hA : v ∈ D.nd.Q i ∨ v ∈ placesOver D.host.E D.host.pde ∨
      (D.nd.l i = D.host.pde ∧ v ∈ placesOver D.host.E D.host.pde')
  · have hjv : v ∈ D.nd.Q i ∨ (v ∈ D.nd.S i ∧ (v ∈ placesOver D.host.E D.host.pde ∨
        (D.nd.l i = D.host.pde ∧ v ∈ placesOver D.host.E D.host.pde'))) := by
      rcases hA with h | h
      · exact Or.inl h
      · rcases hv with hS | hQ
        · exact Or.inr ⟨hS, h⟩
        · exact Or.inl hQ
    have hχ : D.nd.chi i 1 g = 1 := hjc.1 v hjv g hg
    exact ⟨fun x => r_wild_diag D i r h32 hHG hr v hv hA g hg hχ x, hχ⟩
  · have hS : v ∈ D.nd.S i := hv.resolve_right fun h => hA (Or.inl h)
    obtain ⟨k, hk⟩ : ∃ k, v ∈ placesOver D.host.E (D.host.g k) := by
      obtain ⟨h1, -⟩ := (D.nd.S_def i v).1 hS
      rcases h1 with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exfalso
        split_ifs at h with he
        · exact hA (Or.inr (Or.inr ⟨he, h⟩))
        · exact hA (Or.inr (Or.inl h))
    obtain ⟨hL, hIne⟩ := hLG v hS ⟨k, hk⟩
    exact ⟨fun x => r_wild_over_g D i r hr v hvl hL hIne g hg x, chi_wild_over_g D i v hS k hk g hg⟩
end GlobalTheory.WildSetSQ
