-- Prove2me | solution 1 for GlobalTheory.FibreVanishGen.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:26:39.44749+00:00
-- url     : https://prove2.me/submissions/f12fd512-f672-4935-a049-3909137be75b

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_e9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomologyVanishingSpecializes
import Theorems.hex_f9.hex_0a.Thm_GlobalTheory_FibreVanishGen_subsingleton_homology_iff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_52.hex_39.Thm_GlobalTheory_LogPair_SameDiv_symm
import Theorems.hex_42.hex_03.Thm_GlobalTheory_exists_finite_projective_complex_quasiIso
import Theorems.hex_e2.hex_36.Thm_GlobalTheory_semicontinuity_finite_projective_complex
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
set_option autoImplicit false
attribute [local instance] RingHom.ker_isPrime PrimeSpectrum.isPrime
noncomputable section
open GlobalTheory GlobalTheory.FibreVanishGen
namespace GlobalTheory.FibreVanishGen
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (C : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ), (∀ p, n < p → IsZero (C.X p)) → (∀ p, Module.Flat R (C.X p)) → (∀ p, Module.Finite R (C.homology p)) → ∀ (κ₁ κ₂ : Type) [Field κ₁] [Field κ₂] (g₁ : R →+* κ₁) (g₂ : R →+* κ₂), RingHom.ker g₂ ≤ RingHom.ker g₁ → ∀ q : ℕ, Subsingleton ((((ModuleCat.extendScalars.{0, 0, 0} g₁).mapHomologicalComplex _).obj C).homology q) → Subsingleton ((((ModuleCat.extendScalars.{0, 0, 0} g₂).mapHomologicalComplex _).obj C).homology q) := by
  intro R _ _ C n hn hflat hfin κ₁ κ₂ _ _ g₁ g₂ hle q h1
  obtain ⟨K, φ, hKn, hKfin, -, hKproj, -, -, hext⟩ :=
    exists_finite_projective_complex_quasiIso C n hn hflat hfin
  have tr : ∀ (κ : Type) [Field κ] (g : R →+* κ),
      Subsingleton ((((ModuleCat.extendScalars.{0, 0, 0} g).mapHomologicalComplex _).obj C).homology q) ↔
      Subsingleton ((((ModuleCat.extendScalars.{0, 0, 0} g).mapHomologicalComplex _).obj K).homology q) := by
    intro κ _ g
    letI := g.toAlgebra
    haveI := hext κ
    exact (asIso (HomologicalComplex.homologyMap
      (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R κ)).mapHomologicalComplex _).map φ) q)
      ).toLinearEquiv.toEquiv.subsingleton_congr.symm
  haveI := hKfin
  haveI := hKproj
  obtain ⟨hfinH, hsc, -⟩ := semicontinuity_finite_projective_complex K n hKn
  let P₁ : PrimeSpectrum R := ⟨RingHom.ker g₁, RingHom.ker_isPrime g₁⟩
  let P₂ : PrimeSpectrum R := ⟨RingHom.ker g₂, RingHom.ker_isPrime g₂⟩
  have h1' := (subsingleton_homology_iff K g₁ q).1 ((tr κ₁ g₁).1 h1)
  have hP₁ : Module.finrank P₁.asIdeal.ResidueField ((((ModuleCat.extendScalars
      (algebraMap R P₁.asIdeal.ResidueField)).mapHomologicalComplex _).obj K).homology q) < 1 := by
    rw [Module.finrank_zero_of_subsingleton]
    exact zero_lt_one
  have hsp : P₂ ⤳ P₁ := (PrimeSpectrum.le_iff_specializes P₂ P₁).1 hle
  have hP₂ := ((hsc q P₁ 1 hP₁).filter_mono (specializes_iff_nhds.1 hsp)).self_of_nhds
  haveI := hfinH q P₂
  have h2' : Subsingleton ((((ModuleCat.extendScalars
      (algebraMap R P₂.asIdeal.ResidueField)).mapHomologicalComplex _).obj K).homology q) :=
    Module.finrank_zero_iff.1 (Nat.lt_one_iff.1 hP₂)
  exact (tr κ₂ g₂).2 ((subsingleton_homology_iff K g₂ q).2 h2')
end GlobalTheory.FibreVanishGen
