-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNormLocal.exists_unit_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:52.889988+00:00
-- url     : https://prove2.me/submissions/b4f724b2-ad1d-4553-85d1-031ac4ac3b5e

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_46.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjMulEq
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_64.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneUnitHilbertNinety
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_CompanionTheory_UnitNormLocal_exists_isUnit_conj_mul_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_f5.hex_6f.Thm_GlobalTheory_T_placeConjugation_properties_cmField
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNormLocal
open IsLocalRing
namespace GlobalTheory.CompanionTheory.UnitNormLocal
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (w : Pl E), ¬ IsSplitAt w → ∀ c : w.adicCompletion E, cj w c = c → Valued.v c = 1 → ∃ s : w.adicCompletion E, Valued.v s = 1 ∧ cj w s * s = c := by
  intro E _ _ _ hU w hw c hcj hcv
  obtain ⟨-, hinv, hval, hns, -⟩ := GlobalTheory.T.placeConjugation_properties_cmField E hU w
  obtain ⟨-, ⟨ϖ, q, hI, -⟩, -, -⟩ := hns hw
  obtain ⟨-, -, -, -, ⟨x₀, hx₀, hx⟩, hq, hcard⟩ := hI
  haveI := Formalism.BasicNotions.Examples₂.adicInt_henselian (K := E) w
  have hfin : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) := by
    refine Nat.finite_of_card_ne_zero ?_
    have h := hcard
    have h2 : q ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
    rw [← h] at h2
    exact h2
  have hmem : ∀ x : w.adicCompletionIntegers E, cj w x ∈ w.adicCompletionIntegers E := by
    intro x
    have hx2 := x.2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hx2 ⊢
    rwa [hval]
  let σ : w.adicCompletionIntegers E →+* w.adicCompletionIntegers E :=
    ((cj w).comp (w.adicCompletionIntegers E).subtype).codRestrict _ hmem
  have hσc : ∀ x, ((σ x : w.adicCompletionIntegers E) : w.adicCompletion E) = cj w x := fun _ => rfl
  have hunit : ∀ x : w.adicCompletionIntegers E, IsUnit x ↔ Valued.v (x : w.adicCompletion E) = 1 :=
    fun x => (Formalism.BasicNotions.Examples₂.adicInt_integers w).isUnit_iff_valuation_eq_one
  have hσ : ∀ x, σ (σ x) = x := fun x => Subtype.ext (hinv _)
  let y₀ : w.adicCompletionIntegers E := ⟨x₀, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact hx₀⟩
  have hy : IsUnit (σ y₀ - y₀) := (hunit _).2 hx
  let c₀ : w.adicCompletionIntegers E := ⟨c, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact hcv.le⟩
  have hc₀ : IsUnit c₀ := (hunit _).2 hcv
  obtain ⟨s, hs, hsc⟩ := exists_isUnit_conj_mul_eq σ hσ y₀ hy c₀ hc₀ (Subtype.ext hcj)
  exact ⟨s, (hunit s).1 hs, congrArg Subtype.val hsc⟩
end GlobalTheory.CompanionTheory.UnitNormLocal
