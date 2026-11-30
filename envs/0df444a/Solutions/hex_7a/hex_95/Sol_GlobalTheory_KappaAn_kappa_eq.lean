-- Prove2me | solution 1 for GlobalTheory.KappaAn.kappa_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:36:15.645517+00:00
-- url     : https://prove2.me/submissions/c451b893-01c5-442a-8d8c-f1c314b51722

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_c2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalTrivialisationIffNormalisedArc
import Theorems.hex_49.hex_ec.Thm_GlobalTheory_KappaAn_exists_ev
import Theorems.hex_d2.hex_db.Thm_GlobalTheory_KappaAn_pow_eq_one_iff
import Theorems.hex_42.hex_1a.Thm_GlobalTheory_KappaAn_ah_ratio
import Theorems.hex_e3.hex_77.Thm_GlobalTheory_AnArc_ah_ne_zero
import Theorems.hex_45.hex_de.Thm_GlobalTheory_ArcPull_psi_val
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_ArcTransport_psi_val
import Theorems.hex_85.hex_fb.Thm_GlobalTheory_GtDict_ex_add_lam
import Theorems.hex_f5.hex_2a.Thm_GlobalTheory_GtDict_ex_zero
import Theorems.hex_ed.hex_86.Thm_GlobalTheory_GtDict_fr_eq_ah_mul
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_76.hex_87.Thm_GlobalTheory_TangentOrigin_ex_zero
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_TauPull_val_tau
import Theorems.hex_83.hex_4c.Thm_GlobalTheory_TauTwist_unitAt_kappa
import Theorems.hex_f1.hex_43.Thm_GlobalTheory_jFK_comp_jK_complex
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_f5.hex_76.Thm_GlobalTheory_top_le_wchart_iff
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__id_top_2b98de8ae8d0
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.KappaAn
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.KappaAn
theorem _root_.solution {n : ℕ} (hc : ∀ y, D₀.c y ^ n = 1) (y y' : d.A.X) :
    algebraMap (FractionRing ℂ) ℂ (TauTwist.kappa hc (d.eX y) (d.eX y')) =
      eTwoPi (d.A.T (n • y) (n • y')) * Complex.exp (Real.pi * d.A.H (n • d.A.ct y) (n • d.A.ct y')) := by
  let p : (Out.TK ℂ).left := Out.jFK (R := ℂ) ℂ (IsLocalRing.closedPoint ℂ)
  obtain ⟨e, he⟩ : ∃ e : ((Out.TK ℂ).left.presheaf.stalk p)ˣ →* ℂ, ∀ (X : Scheme.{0}) (r : (Out.TK ℂ).left ⟶ X)
      (U : X.Opens), r p ∈ U → ∀ a : Γ(X, U)ˣ, e (gm r p U a) = valAt' (Out.jFK (R := ℂ) ℂ ≫ r) U a.val :=
    exists_ev (Y := (Out.TK ℂ).left) (Out.jFK (R := ℂ) ℂ)
  choose J hJ using fun q : (Out.TK ℂ).left ⟶ D₀.P.A.left => exists_chart D₀.P.isLB (q p)
  have hG : Good D₀.P.L p J := hJ
  let z₀ : (Out.TK ℂ).left ⟶ D₀.P.A.left := (toUnit (Out.TK ℂ)).left ≫ eSec D₀.P.A
  have hz : Out.jFK (R := ℂ) ℂ ≫ (toUnit (Out.TK ℂ)).left = 𝟙 (Sp ℂ) := jFK_comp_jK_complex
  have h0 : ⊤ ≤ (d.u.ex 0).left ⁻¹ᵁ D₀.P.L.U (J z₀) := by
    have : (d.u.ex 0).left = Out.jFK (R := ℂ) ℂ ≫ z₀ := by
      rw [d.ex_zero, ← Category.assoc, hz]; exact (Category.id_comp _).symm
    rw [this]
    exact (top_le_preimage_iff_mem _ _).2 (hJ z₀)
  have f0 := d.u.fr_ne _ _ h0
  have hψ : ∀ (x : d.A.X) (l : d.A.abelian₂), d.A.ct x = l →
      e (val (D₀.psi (d.eX x)) (𝟙 _) p J) = d.A.psi x * d.A.ah l 0 * (d.u.fr (J z₀) 0)⁻¹ := fun x l hl => by
    have h1 : D₀.c (d.eX x) = η[D₀.P.A] := by
      rw [← d.ex_ct, hl, ← d.ex_zero, ← d.ex_add_lam 0 l, zero_add]
    have h2 : Out.ptK (D₀.c (d.eX x)) = z₀ := by rw [h1]; rfl
    have h3 : ⊤ ≤ (d.u.ex (d.A.ct x)).left ⁻¹ᵁ D₀.P.L.U (J z₀) := by rw [d.ex_ct, h1, ← d.ex_zero]; exact h0
    rw [val_of _ _ _ _ (fun _ => J z₀) (fun _ => by rw [Category.id_comp, h2])]
    have hm : (𝟙 (Out.TK ℂ).left : _ ⟶ _) p ∈
        LB.wchart D₀.P.L (fun _ : PUnit => Out.ptK (D₀.c (d.eX x))) fun _ => J z₀ := by
      rw [h2]; exact Set.mem_iInter.2 fun _ => hJ z₀
    refine (he _ _ _ hm _).trans ?_
    rw [Category.comp_id]
    refine (d.psi_val x (fun _ => J z₀) h3).trans ?_
    have h4 := d.fr_eq_ah_mul l (J z₀) 0 h0
    have h5 := d.A.ah_ne_zero l 0
    have h6 := d.u.fr_ne _ _ h3
    rw [zero_add] at h4
    rw [hl] at h6 ⊢
    rw [h4]
    field_simp
  have hρ : e (val D₀.rigK (𝟙 _) p J) = d.u.fr (J z₀) 0 := by
    have h1 : ⊤ ≤ (D₀.P.L.pull (eSec D₀.P.A)).U fun _ => J z₀ := by
      have := (top_le_wchart_iff D₀.P.L (fun _ : PUnit => eSec D₀.P.A) (fun _ => J z₀) (𝟙 (Sp ℂ))).2 fun _ => by
        rw [d.ex_zero] at h0
        exact (Category.id_comp (eSec D₀.P.A)).symm ▸ h0
      exact this
    rw [Out.DegPre.rigK, val_pull hG, val_of _ _ _ _ (fun _ => J z₀) (fun _ => by rw [Category.id_comp])]
    refine (he _ _ _ (h1 trivial) _).trans ?_
    rw [Category.id_comp, hz]
    exact (d.isRig _ h1).symm
  have hk := congrArg e ((TauTwist.unitAt_kappa hc (d.eX y) (d.eX y') hG).trans (TauTwist.val_tau D₀ _ _ _ hG))
  have hl : ∀ x, d.A.ct (n • x) ∈ d.A.abelian₂ := fun x => by
    rw [map_nsmul]; exact (pow_eq_one_iff d n x).1 (hc _)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, ← map_nsmul, ← map_nsmul, ← map_add, hρ,
    hψ (n • y) ⟨_, hl y⟩ rfl, hψ (n • y') ⟨_, hl y'⟩ rfl,
    hψ (n • y + n • y') (⟨_, hl y⟩ + ⟨_, hl y'⟩) (map_add _ _ _), ah_ratio, d.A.psi_add] at hk
  have hu : e (TauTwist.unitAt (𝟙 (Out.TK ℂ).left) p (TauTwist.kappa hc (d.eX y) (d.eX y'))) =
      algebraMap (FractionRing ℂ) ℂ (TauTwist.kappa hc (d.eX y) (d.eX y')) := by
    generalize TauTwist.kappa hc (d.eX y) (d.eX y') = t
    refine (he _ _ ⊤ trivial _).trans ?_
    have := GlobalTheory.valAt'_comp (𝟙 (Sp ℂ)) (Out.jFK (R := ℂ) ℂ) ⊤ (unitOn t).val
    rw [Category.id_comp] at this
    rw [Category.comp_id]
    refine this.symm.trans ?_
    exact (congrArg (valAt' (𝟙 (Sp ℂ)) ⊤) (congrArg (fun e => e.hom t.val)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap (FractionRing ℂ) ℂ)))).symm).trans
      (valAt'_id_top _)
  rw [← hu, hk, ← map_nsmul, ← map_nsmul]
  have := (d.A.psi (n • y)).ne_zero
  have := (d.A.psi (n • y')).ne_zero
  have := d.A.ah_ne_zero ⟨_, hl y⟩ 0
  have := d.A.ah_ne_zero ⟨_, hl y'⟩ 0
  field_simp
end GlobalTheory.KappaAn
