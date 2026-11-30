-- Prove2me | solution 1 for GlobalTheory.FieldSize.exists_sz_capitulation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:49:21.174866+00:00
-- url     : https://prove2.me/submissions/a8b9a25c-d60c-4000-8d84-d4173a906512

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_FieldSize_Capit_isPrincipal_mono
import Theorems.hex_6c.hex_f9.Thm_P2M_GlobalTheory_FieldSize_Capit_sz_mono__9e7e430587ff
import Theorems.hex_44.hex_ae.Thm_GlobalTheory_FieldSize_Capit_induct
import Theorems.hex_7e.hex_6e.Thm_GlobalTheory_FieldSize_finiteDimensional_of_sz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize
open Capit
namespace GlobalTheory.FieldSize
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (φ : E →+* ℂ) (F : IntermediateField ℚ ℂ) (a b : ℝ), Sz F a b → (∀ x, φ x ∈ F) → ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ Sz F' (a + Real.log (classNumber E)) (b + Real.log (classNumber E)) ∧ ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], F' ≤ K → ∀ 𝔞 : Ideal (𝓞 E), ∃ β : K, Submodule.span (𝓞 K) {β} = Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, (x : ℂ) = φ (a : E)} := by
  intro E _ _ φ F a b hF h
  haveI := finiteDimensional_of_sz hF
  haveI : NumberField F := NumberField.mk
  obtain ⟨L, hFL, hL, hall⟩ := induct φ _ F a b h hF rfl
  set m := (clMap (intMap φ F h) (intMap_injective φ F h)).ker.index with hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hmh : m ≤ classNumber E := by
    rw [classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)
  have hlog : Real.log m ≤ Real.log (classNumber E) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hmh)
  refine ⟨L, hFL, sz_mono' hL (by linarith) (by linarith), fun K _ hLK 𝔞 => ?_⟩
  have hK : ∀ x, φ x ∈ K := fun x => hLK (hFL (h x))
  have hp : (𝔞.map (intMap φ K hK)).IsPrincipal := by
    by_cases h0 : 𝔞 = ⊥
    · rw [h0, Ideal.map_bot]; infer_instance
    · exact isPrincipal_mono φ hLK _ _ (hall ⟨𝔞, mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩)
  obtain ⟨y, hy⟩ := hp
  refine ⟨(y : K), ?_⟩
  have h1 := congrArg (IsLocalization.coeSubmodule K) hy
  rw [Ideal.submodule_span_eq, IsLocalization.coeSubmodule_span_singleton, Ideal.map,
    IsLocalization.coeSubmodule_span] at h1
  refine h1.symm.trans ?_
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨_, ⟨a, ha, rfl⟩, Subtype.ext hx.symm⟩
end GlobalTheory.FieldSize
