-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.degZero_hodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:17.296819+00:00
-- url     : https://prove2.me/submissions/65450f87-680c-4f5d-bbb5-276d6d50cd69

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_6d.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeLat_degZero_iff
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_mem_eigSp_actH
import Theorems.hex_97.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_detLat_hodge
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
variable {Ω : Type} [Field Ω] {E : Type} [Field E] [NumberField E]
variable (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E)
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable (hA : ∀ p a, chi σ a ∈ regAt ξ p) (h2 : Module.finrank ℚ E = 2)
    (hω : ω - bar ω ≠ 0) (hdvd : ∀ a, ω - bar ω ∣ a - bar a) (L : Lat ξ Ω) (HL : Lat ξ (Ω × Module.Dual Ω Ω))
    (hloc : ∀ p : Cpt ξ, ∃ U : X.Opens, p.1 ∈ U ∧ ∃ t : Ω, t ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ U →
      L q = Submodule.span (regAt ξ q) {t} ∧ HL q = latH (regAt ξ q) (chi σ (ω - bar ω)) t)
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution (ϖ : Ω) : (hodge σ bar ω hA h2 hω hdvd L HL hloc).DegZero σ ϖ ↔ NumTrivMod L ϖ := by
  rw [HodgeLat.degZero_iff _ σ (u := fun _ => (1, 0)) (by rw [linearIndependent_unique_iff]; simp), detLat_hodge]
  ext y
  rw [Set.range_const, Submodule.mem_span_singleton]
  refine Iff.trans ?_ (mem_eigSp_actH σ bar ω hω y).symm
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · exact fun hy => ⟨y.1, Prod.ext (by simp) (by simp [hy])⟩
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
