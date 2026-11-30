-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_chart_cover_836776b06da0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:05.119441+00:00
-- url     : https://prove2.me/submissions/f4b96bfb-af8d-4265-9bba-6c0bf7b8da28

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_d0.hex_ca.Thm_P2M_FubiniStudyChowHeightFormula__Adr_fe_of_etale_64cca03b2ebd
import Theorems.hex_a2.hex_54.Thm_P2M_FubiniStudyChowHeightFormula__Adr_sec_smooth_d374bdb1cac9
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_d6.hex_7e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
import Theorems.hex_a3.hex_86.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
attribute [local simp] P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (hs : Smooth s) : ⨆ U : Chart s, U.1.1 = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  rw [TopologicalSpace.Opens.mem_iSup]
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  letI algV : Algebra R Γ(X, V) := (secMap s V).hom.toAlgebra
  have hsmV : Algebra.Smooth R Γ(X, V) := by
    have e : V ≤ s ⁻¹ᵁ (⊤ : (Sp R).Opens) := le_top
    have H1 : (s.appLE ⊤ V e).hom.Smooth := hs.smooth_appLE (isAffineOpen_top (Sp R)) hV e
    have H0 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Smooth :=
      RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
    exact H0.comp H1
  obtain ⟨S, hS, hSt⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R Γ(X, V)
  have hcov := (hV.iSup_basicOpen_eq_self_iff (s := S)).2 hS
  rw [← hcov, TopologicalSpace.Opens.mem_iSup] at hxV
  obtain ⟨⟨g, hgS⟩, hxg⟩ := hxV
  let W : X.affineOpens := ⟨X.basicOpen g, hV.basicOpen g⟩
  refine ⟨⟨W, ?_, ?_⟩, hxg⟩
  · exact RingHom.flat_algebraMap_iff.1
      (RingHom.Smooth.flat (RingHom.smooth_algebraMap.2 (sec_smooth hs W)))
  · haveI := hSt g hgS
    obtain ⟨d, g', hg'C, hg'e⟩ :=
      RingHom.IsStandardSmooth.exists_etale_mvPolynomial (RingHom.isStandardSmooth_algebraMap.2 this)
    haveI : IsLocalization.Away g Γ(X, X.basicOpen g) := hV.isLocalization_basicOpen g
    let e : Localization.Away g ≃ₐ[Γ(X, V)] Γ(X, X.basicOpen g) :=
      IsLocalization.algEquiv (Submonoid.powers g) _ _
    have he : (e : Localization.Away g →+* Γ(X, X.basicOpen g)).FormallyEtale := by
      letI := (e : Localization.Away g →+* Γ(X, X.basicOpen g)).toAlgebra
      show Algebra.FormallyEtale (Localization.Away g) Γ(X, X.basicOpen g)
      exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ => rfl))
    have hcompat : ∀ r, e (algebraMap R (Localization.Away g) r) = algebraMap R (Sec s W.1) r := by
      intro r
      rw [IsScalarTower.algebraMap_apply R Γ(X, V) (Localization.Away g), e.commutes]
      show (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((secMap s V).hom r) =
        (secMap s (X.basicOpen g)).hom r
      rw [← CommRingCat.comp_apply]
      have key := Scheme.Hom.appLE_map s (U := ⊤) (V := V) (V' := X.basicOpen g) le_top
        (homOfLE (X.basicOpen_le g)).op
      simp only [secMap, Category.assoc]
      exact congrArg (fun φ => ConcreteCategory.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ φ) r) key
    let tr : MvPolynomial (Fin d) R →+* Sec s W.1 := (e : Localization.Away g →+* Γ(X, X.basicOpen g)).comp g'
    refine ⟨d, { tr with commutes' := fun r => ?_ }, ?_⟩
    · show e (g' (MvPolynomial.C r)) = algebraMap R (Sec s W.1) r
      rw [← RingHom.comp_apply g' MvPolynomial.C, hg'C]
      exact hcompat r
    · exact RingHom.FormallyEtale.comp (fe_of_etale hg'e) he
end FubiniStudyChowHeightFormula₂.Adr
