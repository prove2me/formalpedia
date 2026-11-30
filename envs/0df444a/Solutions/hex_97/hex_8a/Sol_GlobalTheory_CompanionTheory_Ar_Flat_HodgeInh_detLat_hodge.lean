-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.detLat_hodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:50:21.80967+00:00
-- url     : https://prove2.me/submissions/bd310cb0-6e25-45ac-9a94-abe5093bfe56

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_0b.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_detLat_one
import Theorems.hex_6b.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_eigProj_actH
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
theorem _root_.solution :
    detLat ((hodge σ bar ω hA h2 hω hdvd L HL hloc).quot σ) (fun _ : Fin 1 => (1, 0)) = L := by
  funext p
  obtain ⟨U, hU, t, ht, h⟩ := hloc p
  have e1 : (hodge σ bar ω hA h2 hω hdvd L HL hloc).quot σ p =
      (L p).map ((LinearMap.inl Ω Ω (Module.Dual Ω Ω)).restrictScalars (regAt ξ p)) := by
    conv_rhs => rw [← (hodge σ bar ω hA h2 hω hdvd L HL hloc).map_fst]
    rw [Lat.map, ← Submodule.map_comp, HodgeLat.quot, Lat.map]
    congr 1
    exact LinearMap.ext fun y => eigProj_actH σ bar ω hω y
  rw [(h p hU).1]
  refine detLat_one _ (by simp) p ht ?_
  rw [e1, (h p hU).1, Submodule.map_span, Set.image_singleton]
  simp
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
