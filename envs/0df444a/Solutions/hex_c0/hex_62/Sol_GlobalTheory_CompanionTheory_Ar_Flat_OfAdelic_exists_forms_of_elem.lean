-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic.exists_forms_of_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:49:03.399889+00:00
-- url     : https://prove2.me/submissions/0934c9ec-e396-4140-80dd-084277df6e7a

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralClosurePlaceRingsDataStatement
import Definitions.hex_56.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariantStatement
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_fe.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalLatticeHeightFormula
import Theorems.hex_63.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_cMon
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_chart_form
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_cMon
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
open UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
theorem _root_.solution {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} (hO : OverInt y φ) {α : F} (hα : α ≠ 0) :
    ∃ (d : K → ℕ) (P Q : MRing ι), IsMultiHomog P d ∧ IsMultiHomog Q d ∧ aeval y Q ≠ 0 ∧
      aeval y P = φ α * aeval y Q := by
  classical
  choose c hc using hO.1
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) α
  have hb : algebraMap (𝓞 F) F b ≠ 0 := (div_ne_zero_iff.1 hα).2
  have h1 : φ (algebraMap (𝓞 F) F a) ∈ chartRingZ y c := hO.2 c hc a
  have h2 : φ (algebraMap (𝓞 F) F b) ∈ chartRingZ y c := hO.2 c hc b
  obtain ⟨m, G, hG, e1⟩ := chart_form hc h1
  obtain ⟨m', G', hG', e2⟩ := chart_form hc h2
  have hY : ∀ n : K → ℕ, (∏ k, y ⟨k, c k⟩ ^ n k) ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
  have hφb : φ (algebraMap (𝓞 F) F b) ≠ 0 := (map_ne_zero φ).2 hb
  refine ⟨m + m', G * cMon c m', G' * cMon c m, homog_mul hG (homog_cMon c m'), ?_, ?_, ?_⟩
  · rw [add_comm m m']
    exact homog_mul hG' (homog_cMon c m)
  · rw [map_mul, aeval_cMon, ← e2]
    exact mul_ne_zero (mul_ne_zero hφb (hY _)) (hY _)
  · rw [map_mul, map_mul, aeval_cMon, aeval_cMon, ← e1, ← e2, map_div₀]
    field_simp
end GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
