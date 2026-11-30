-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic.exists_forms_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:49:51.734796+00:00
-- url     : https://prove2.me/submissions/e97cf963-2ea1-4c02-b2de-d27d134da102

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralClosurePlaceRingsDataStatement
import Definitions.hex_56.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariantStatement
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_fe.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalLatticeHeightFormula
import Theorems.hex_63.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_cMon
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_cMon
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul
import Theorems.hex_46.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_zpow_factor
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
open UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
theorem _root_.solution {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} (hO : OverInt y φ) (hB : Birational y) (a : K → ℤ)
    (c₀ : Ω) : ∃ (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg ∧ IsMultiHomog h dh ∧
      (∀ k, (dg k : ℤ) - dh k = a k) ∧ aeval y h ≠ 0 ∧ aeval y g = c₀ * aeval y h := by
  classical
  choose c hc using hO.1
  obtain ⟨d, g, h, hg, hh, hne, e⟩ := hB (c₀ * ∏ k, y ⟨k, c k⟩ ^ (-(a k)))
  let ap : K → ℕ := fun k => (a k).toNat
  let am : K → ℕ := fun k => (-a k).toNat
  have hpm : ∀ k, (ap k : ℤ) - am k = a k := fun k => by simp only [ap, am]; omega
  have hY : ∀ n : K → ℕ, (∏ k, y ⟨k, c k⟩ ^ n k) ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
  refine ⟨d + ap, d + am, g * cMon c ap, h * cMon c am, homog_mul hg (homog_cMon c ap),
    homog_mul hh (homog_cMon c am), fun k => ?_, ?_, ?_⟩
  · have := hpm k
    simp only [Pi.add_apply]
    push_cast
    omega
  · rw [map_mul, aeval_cMon]
    exact mul_ne_zero hne (hY _)
  · have hZ := zpow_factor (a := ap) (b := am) (fun k => y ⟨k, c k⟩) hc
    simp only [hpm] at hZ
    rw [map_mul, map_mul, aeval_cMon, aeval_cMon, e, ← hZ]
    ring
end GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
