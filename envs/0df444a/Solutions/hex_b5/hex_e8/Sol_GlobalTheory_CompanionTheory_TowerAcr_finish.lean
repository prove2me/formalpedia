-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerAcr.finish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:06.876343+00:00
-- url     : https://prove2.me/submissions/b6eb1ff2-884a-48de-871f-94a92aee056d

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalPropertyStatement
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift
import Theorems.hex_1e.hex_88.Thm_GlobalTheory_CompanionTheory_TowerAcr_roots_eq
import Theorems.hex_bb.hex_dd.Thm_GlobalTheory_CompanionTheory_TowerAcr_nil_of
import Theorems.hex_15.hex_51.Thm_GlobalTheory_CompanionTheory_EtNil_lift_unique
import Theorems.hex_4d.hex_e1.Thm_GlobalTheory_CompanionTheory_PerfectWittMaps_lift_unique
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerAcr
namespace GlobalTheory.CompanionTheory.TowerAcr
theorem _root_.solution {O R Λ : Type} [CommRing O] [CommRing R] [CommRing Λ] {a : O →+* R} {d : ℕ} {T : Fin d → R}
    {I : Ideal Λ} {κ : O →+* Λ ⧸ I} (𝓛 : Lift a T Λ I κ) {l n : ℕ} (hl : l.Prime) (hn : n ≠ 0)
    (X : RootExt l 𝓛.D 𝓛.t) (J : Ideal X.E) (hln : (l : X.E) ^ n = 0)
    (hJ : ∀ u ∈ J, u ^ l ∈ Ideal.span {(l : X.E)}) (hIJ : ∀ x ∈ I, algebraMap 𝓛.D X.E (𝓛.i x) ∈ J)
    (g' : R →+* X.E ⧸ J)
    (hg' : ∀ r z, Ideal.Quotient.mk (I.map 𝓛.i) z = 𝓛.j r → Ideal.Quotient.mk J (algebraMap 𝓛.D X.E z) = g' r)
    {P : Type} [CommRing P] (φ : 𝓛.D →+* P) (e' : P →+* X.E) (τ : Fin d → ℕ → P)
    (hτ : ∀ k m, τ k (m + 1) ^ l = τ k m) (h0 : ∀ k, φ (𝓛.t k) = τ k 0)
    (hi : ∀ x, e' (φ (𝓛.i x)) = algebraMap 𝓛.D X.E (𝓛.i x)) (hr : ∀ k m, e' (τ k m) - X.r k m ∈ J)
    (hD : ∀ r z, Ideal.Quotient.mk (I.map 𝓛.i) z = 𝓛.j r → Ideal.Quotient.mk J (e' (φ z)) = g' r)
    (e : X.E →+* P) (he : ∀ z, e (algebraMap 𝓛.D X.E z) = φ z) (her : ∀ k m, e (X.r k m) = τ k m) :
    ∀ x, e' (e x) = x := by
  have hroot : ∀ k m, e' (τ k m) = X.r k m := by
    intro k m
    have h := roots_eq hl hn hln J hJ (fun m => e' (τ k m)) (fun m => X.r k m)
      (fun m => by show e' (τ k (m + 1)) ^ l = e' (τ k m); rw [← map_pow, hτ])
      (fun m => X.r_succ k m) (fun m => hr k m)
    exact congrFun h m
  have hmod : ∀ z, Ideal.Quotient.mk J (e' (φ z)) = Ideal.Quotient.mk J (algebraMap 𝓛.D X.E z) := by
    have hh : ∀ x ∈ I, ((Ideal.Quotient.mk J).comp ((algebraMap 𝓛.D X.E).comp 𝓛.i)) x = 0 := by
      intro x hx
      simp only [RingHom.comp_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ x hx)
    have hg : ∀ o x, Ideal.Quotient.mk I x = κ o →
        g' (a o) = ((Ideal.Quotient.mk J).comp ((algebraMap 𝓛.D X.E).comp 𝓛.i)) x := by
      intro o x hx
      simp only [RingHom.comp_apply]
      exact (hg' (a o) (𝓛.i x) (𝓛.hj o x hx).symm).symm
    obtain ⟨f, -, huniq⟩ := 𝓛.univ (X.E ⧸ J) ((Ideal.Quotient.mk J).comp ((algebraMap 𝓛.D X.E).comp 𝓛.i)) g' hh hg
    have e1 := huniq ((Ideal.Quotient.mk J).comp (e'.comp φ))
      ⟨RingHom.ext fun x => by simp only [RingHom.comp_apply]; rw [hi], fun r z hz => hD r z hz⟩
    have e2 := huniq ((Ideal.Quotient.mk J).comp (algebraMap 𝓛.D X.E))
      ⟨RingHom.ext fun x => by simp only [RingHom.comp_apply], fun r z hz => hg' r z hz⟩
    intro z
    exact RingHom.congr_fun (e1.trans e2.symm) z
  have hφ : e'.comp φ = algebraMap 𝓛.D X.E := by
    letI : Algebra (MvPolynomial (Fin d) Λ) 𝓛.D := (MvPolynomial.eval₂Hom 𝓛.i 𝓛.t).toAlgebra
    haveI : Algebra.Etale (MvPolynomial (Fin d) Λ) 𝓛.D := 𝓛.et
    letI : Algebra (MvPolynomial (Fin d) Λ) X.E :=
      ((algebraMap 𝓛.D X.E).comp (MvPolynomial.eval₂Hom 𝓛.i 𝓛.t)).toAlgebra
    have hcomp : (e'.comp φ).comp (MvPolynomial.eval₂Hom 𝓛.i 𝓛.t)
        = (algebraMap 𝓛.D X.E).comp (MvPolynomial.eval₂Hom 𝓛.i 𝓛.t) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        exact hi c
      · intro k
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        rw [h0, hroot, X.r_zero]
    let h₁ : 𝓛.D →ₐ[MvPolynomial (Fin d) Λ] X.E :=
      { toRingHom := e'.comp φ, commutes' := fun q => RingHom.congr_fun hcomp q }
    let h₂ : 𝓛.D →ₐ[MvPolynomial (Fin d) Λ] X.E :=
      { toRingHom := algebraMap 𝓛.D X.E, commutes' := fun q => rfl }
    have h12 := GlobalTheory.CompanionTheory.EtNil.lift_unique J (nil_of hln J hJ) h₁ h₂ (fun z => hmod z)
    exact congrArg AlgHom.toRingHom h12
  have hid : e'.comp e = RingHom.id X.E := by
    obtain ⟨g, -, huniq⟩ := X.univ X.E (algebraMap 𝓛.D X.E) X.r X.r_zero X.r_succ
    have e1 := huniq (e'.comp e) ⟨RingHom.ext fun z => by
        simp only [RingHom.comp_apply]; rw [he]; exact RingHom.congr_fun hφ z,
      fun k m => by simp only [RingHom.comp_apply]; rw [her, hroot]⟩
    have e2 := huniq (RingHom.id X.E) ⟨RingHom.ext fun z => rfl, fun k m => rfl⟩
    exact e1.trans e2.symm
  intro x
  exact RingHom.congr_fun hid x
end GlobalTheory.CompanionTheory.TowerAcr
