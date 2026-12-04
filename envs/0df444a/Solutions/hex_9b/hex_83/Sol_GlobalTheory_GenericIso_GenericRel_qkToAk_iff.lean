-- Prove2me | solution 1 for GlobalTheory.GenericIso.GenericRel.qkToAk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:07:21.88675+00:00
-- url     : https://prove2.me/submissions/24887b97-4264-4c62-9c6a-020db92cade7

import Mathlib
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyPullbackGeneric
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExpandsGOfGenericRel
import Definitions.hex_40.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericRel
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_2c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericIsoOfUniformisationsIsoData
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_GenericIso_GenericRel_exists_iso
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_f3.hex_0d.Thm_GlobalTheory_FieldBaseChange_expandsF_bijective
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_bf.hex_16.Thm_GlobalTheory_PhiPull_base_eq
import Theorems.hex_31.hex_68.Thm_GlobalTheory_PhiPull_phiVal_pull
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_RigidSections_exists_pull
import Theorems.hex_6c.hex_b6.Thm_GlobalTheory_RigidSections_prF_fst
import Theorems.hex_05.hex_8e.Thm_GlobalTheory_RigidSections_prF_snd
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_b7.hex_04.Thm_GlobalTheory_ThetaBaseChange_exists_theta_moved
import Theorems.hex_23.hex_48.Thm_GlobalTheory_ThetaBaseChange_pow_eq_one_of_push
import Theorems.hex_b2.hex_45.Thm_GlobalTheory_ThetaDescent_exists_pmaps_up
import Theorems.hex_51.hex_5d.Thm_GlobalTheory_ThetaDescent_exists_theta_pulled
import Theorems.hex_fe.hex_0d.Thm_GlobalTheory_ThetaDescent_pow_eq_one_of_pull
import Theorems.hex_75.hex_34.Thm_GlobalTheory_ThetaDescent_sec_eq_of_pull
import Theorems.hex_73.hex_55.Thm_GlobalTheory_ThickIso_exists_iso
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d2.hex_1a.Thm_GlobalTheory_phiRel_transport
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e3.hex_76.Thm_P2M_GlobalTheory_FamFieldPull_fam__pr_1c2fe15d99d2
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b0.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_phi
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_79.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phi_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericIso
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaBaseChange GlobalTheory.ThetaDescent GlobalTheory.RigidSections
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G G' : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] {U : Unif I D A G} {U' : Unif I D' A' G'}
  {hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre} {j : ∀ e : ℕ, thickObj R I e G' ≅ thickObj R I e G}
  {Φ : (Over.pullback (jK R)).obj G' ≅ (Over.pullback (jK R)).obj G}
  {wG : LB.Iso (U'.LG.L.pull (pullback.fst G'.hom (jK R))) (U.LG.L.pull (Φ.hom.left ≫ pullback.fst G.hom (jK R)))}
namespace GlobalTheory.GenericIso
namespace GenericRel
theorem _root_.solution (hGl : GlobalFnsSt) (hR : AdmBase R I) (hG : IsSemiAbelian G) (hG' : IsSemiAbelian G')
    (hj : LevelIso U.toUnifPre U'.toUnifPre hD j) (hw : GenericRel U.toUnifPre U'.toUnifPre hD j Φ wG)
    (ψ : A'.A ≅ A.A) [IsMonHom ψ.hom] (hψ : Φ.hom ≫ U.gen.hom = U'.gen.hom ≫ ψ.hom)
    (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ) (hk : 1 ≤ k) (p : QkPt D.toPre F k)
    (p' : QkPt D'.toPre F k) (x' : TFK (R := R) F ⟶ A'.A) (hy : p'.y = hD.xe.symm p.y)
    (hg : IsPullGtF (RingHom.id R) hD F p.g p'.g) :
    QkToAkU U'.toUnifPre F k p' x' ↔ QkToAkU U.toUnifPre F k p (x' ≫ ψ.hom) := by
  have gψ := isGrpPullback_of_iso ψ
  have ht : jFK (R := R) F ≫ 𝟙 _ = jFK (R := R) F := Category.comp_id _
  have hx : x'.left ≫ ψ.hom.left = (x' ≫ ψ.hom).left := rfl
  have hω₁ : (TFK (R := R) F ◁ ψ.inv).left ≫ (fst (TFK (R := R) F) A'.A).left = (fst (TFK (R := R) F) A.A).left :=
    congrArg (fun q => q.left) (whiskerLeft_fst (TFK (R := R) F) ψ.inv)
  have hω₂ : (TFK (R := R) F ◁ ψ.inv).left ≫ (snd (TFK (R := R) F) A'.A).left ≫ ψ.hom.left =
      (snd (TFK (R := R) F) A.A).left :=
    congrArg (fun q => q.left) (show TFK (R := R) F ◁ ψ.inv ≫ snd _ _ ≫ ψ.hom = snd _ _ by simp)
  have hΩ₁ : (TFK (R := R) F ◁ ψ.hom).left ≫ (fst (TFK (R := R) F) A.A).left = (fst (TFK (R := R) F) A'.A).left :=
    congrArg (fun q => q.left) (whiskerLeft_fst (TFK (R := R) F) ψ.hom)
  have hΩ₂ : (TFK (R := R) F ◁ ψ.hom).left ≫ (snd (TFK (R := R) F) A.A).left =
      (snd (TFK (R := R) F) A'.A).left ≫ ψ.hom.left :=
    congrArg (fun q => q.left) (whiskerLeft_snd (TFK (R := R) F) ψ.hom)
  have hΩω : (TFK (R := R) F ◁ ψ.hom).left ≫ (TFK (R := R) F ◁ ψ.inv).left = 𝟙 _ :=
    congrArg (fun q => q.left) (show TFK (R := R) F ◁ ψ.hom ≫ TFK (R := R) F ◁ ψ.inv = 𝟙 _ by simp)
  have hF : ∀ r : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) r) =
      algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (RingHom.id R r)) := fun _ => rfl
  have hΘ₁ := prF_fst hD F
  have hΘ₂ := prF_snd hD F
  choose pl hpl using exists_pull hD F hGl k
  constructor
  · intro H w hw₀
    obtain ⟨w', hw'⟩ := U'.ext
    obtain ⟨hx1, H⟩ := H w' hw'
    obtain ⟨v, hv, hm⟩ := hw.exists_iso hGl hR hG hG' hj ψ hψ hw₀ hw'
    obtain ⟨mv, tr⟩ := hm F k hk
    refine ⟨pow_eq_one_of_pull ht gψ hx hx1, fun θ hθ => ?_⟩
    obtain ⟨θ', hθ', hact⟩ := exists_theta_pulled A.isLB A'.isLB ht gψ hv hω₁ hω₂ hΩ₁ hΩ₂ hΩω θ (x' := x')
      (by rw [hθ]; exact hx)
    obtain ⟨ν', hν', Hν'⟩ := H θ' hθ'
    have hl : ∀ i, DegPre.lineφ D'.toPre F p'.g.b i ≫
        (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) =
        𝟙 _ ≫ DegPre.lineφ D.toPre F p.g.b i := fun i => by
      obtain ⟨hψ, -⟩ := hg.2 0
      fin_cases i
      · exact hψ 3
      · exact hψ 2
    obtain ⟨ν, hν, pm⟩ := exists_pmaps_up ((isGen_iff hD.w).1 hD.w_gen) D.toPre.P.isLB D'.toPre.P.isLB hl ν' hν'
    refine ⟨ν, hν, fun t t₂ s s₂ E E₂ hA => ?_⟩
    have bij := expandsF_bijective U.toUnifPre F hGl hk (U.expand k hk) hw₀
    have bij' := expandsF_bijective U'.toUnifPre F hGl hk (U'.expand k hk) hw'
    have hT := PhiPull.base_eq hF
    have inj : ∀ b b₂, pl b = pl b₂ → b = b₂ := fun b b₂ e => fam_ext fun α j => by
      obtain ⟨α', rfl⟩ := hD.xe.surjective α
      have h₂ := hpl b₂ α'
      rw [← e] at h₂
      exact sec_eq_of_pull D.toPre.P.isLB D'.toPre.P.isLB (IsIso.inv_hom_id (prF hD F))
        (FamFieldPull.famφ_pr hD F hT hΘ₁ hΘ₂ α') (hpl b α') h₂ j
    have key : ∀ a b, U.toUnifPre.ExpandsF F k w a b → ∃ a', Moved v (TFK (R := R) F ◁ ψ.inv).left a' a ∧
        U'.toUnifPre.ExpandsF F k w' a' (pl b) := fun a₀ b₀ E₀ => by
      obtain ⟨a', E⟩ := (bij'.2 (pl b₀)).exists
      obtain ⟨a, ha⟩ := mv a'
      obtain ⟨b, h⟩ := (bij.1 a).exists
      obtain rfl := inj _ _ ((bij'.1 a').unique (tr a' a _ b ha (hpl b) h) E)
      obtain rfl : a = a₀ := (bij.2 b).unique h E₀
      exact ⟨a', ha, E⟩
    obtain ⟨t', m, e⟩ := key t s E
    obtain ⟨t₂', m₂, e₂⟩ := key t₂ s₂ E₂
    have P' := (phiRel_iff hGl p' ν' hν' _ _).1 (Hν' t' t₂' _ _ e e₂ (hact t' t₂' t t₂ m m₂ hA))
    obtain ⟨s₃, P⟩ := exists_phi hGl p ν hν D.tau_bimult s
    have P'' := PhiPull.phiVal_pull hD hT hΘ₁ hΘ₂ hGl p p' hy hg ν ν' hl pm s s₃ _ _ (hpl s) (hpl s₃) P
    obtain rfl := inj _ _ (phi_unique p' ν' P'' P')
    exact (phiRel_iff hGl p ν hν _ _).2 P
  · intro H w' hw'
    obtain ⟨w, hw₀⟩ := U.ext
    obtain ⟨hx1, H⟩ := H w hw₀
    obtain ⟨v, hv, hm⟩ := hw.exists_iso hGl hR hG hG' hj ψ hψ hw₀ hw'
    obtain ⟨mv, tr⟩ := hm F k hk
    refine ⟨pow_eq_one_of_push ht gψ hx hx1, fun θ' hθ' => ?_⟩
    obtain ⟨θ, hθ, hact⟩ := exists_theta_moved A.isLB A'.isLB ht gψ hv hω₁ hω₂ θ' (x := x' ≫ ψ.hom)
      (by rw [hθ']; exact hx)
    obtain ⟨ν, hν, Hν⟩ := H θ hθ
    obtain ⟨ν', hν', Hν'⟩ := GlobalTheory.phiRel_transport hGl R R _ D.toPre D'.toPre hD F hF _ hΘ₁ hΘ₂ k p p' hy hg ν hν
    refine ⟨ν', hν', fun t' t₂' s' s₂' E E₂ hA => ?_⟩
    have bij := (expandsF_bijective U.toUnifPre F hGl hk (U.expand k hk) hw₀).1
    have bij' := (expandsF_bijective U'.toUnifPre F hGl hk (U'.expand k hk) hw').1
    have key : ∀ a' b', U'.toUnifPre.ExpandsF F k w' a' b' → ∃ a b, Moved v (TFK (R := R) F ◁ ψ.inv).left a' a ∧
        U.toUnifPre.ExpandsF F k w a b ∧ pl b = b' := fun a' b' E => by
      obtain ⟨a, ha⟩ := mv a'
      obtain ⟨b, h⟩ := (bij a).exists
      exact ⟨a, b, ha, h, (bij' a').unique (tr a' a _ b ha (hpl b) h) E⟩
    obtain ⟨t, s, m, e, rfl⟩ := key t' s' E
    obtain ⟨t₂, s₂, m₂, e₂, rfl⟩ := key t₂' s₂' E₂
    exact Hν' s s₂ _ _ (hpl s) (hpl s₂) (Hν t t₂ s s₂ e e₂ (hact t' t₂' t t₂ m m₂ hA))
end GenericRel
end GlobalTheory.GenericIso
