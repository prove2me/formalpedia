-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue.pointRule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:17.358352+00:00
-- url     : https://prove2.me/submissions/fbdbc3ae-66b8-4734-9f95-8280db3133db

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_6d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectorsStatement
import Definitions.hex_82.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectorsStatement
import Definitions.hex_3f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRingStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
import Theorems.hex_bf.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_glue_rel
import Theorems.hex_e4.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_exists_basic
import Theorems.hex_ae.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_fpt_under
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_fpt_snd
import Theorems.hex_f7.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_eq_fpt
import Theorems.hex_41.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_range_fpt_subset_iff
import Theorems.hex_22.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_kerPt_residue
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_65.hex_83.Thm_GlobalTheory_T_flat_model_torus_ring
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_T_frame_point_vectors
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
theorem _root_.solution {U : Set (Xo.XF c)} {τ : E →+* ℂ} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
    {Z : CptOver Y U} {φ : FrameFn Xo c} (hτ : τ (H.rt : E) = H.rt0) (hU : IsClopen U) (hl : IsLineFn U τ φ)
    (hf : FlatOnModel Z τ φ) (hp : D.mult τ = D.p) (hq : D.mult (ComplexEmbedding.conjugate τ) = D.q)
    (p : Formalism.L2.Pj.TRing c.F) (z : Formalism.L2.Pj.FrPt Xo c p.R) :
    ∃ s e : p.R, ∀ (F : Type) [Field F] (ψ : p.R →+* F) (y : Sp F ⟶ Xo.XF c), under y = spMap ψ ≫ z.x →
      y ≫ pullback.snd _ _ = spMap (ψ.comp (algebraMap c.F p.R)) →
      (¬ Set.range y ⊆ U → ψ e = 0 ∧ ψ s = 0) ∧ (Set.range y ⊆ U → ψ e = 1 ∧
        ∀ (v : Vecs y D.p) (w : Vecs y D.q) (hp : D.mult τ = D.p) (hq : D.mult (ComplexEmbedding.conjugate τ) = D.q),
          (∀ i, (v i).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u τ (i.cast hp.symm)) →
          (∀ j, (w j).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u (ComplexEmbedding.conjugate τ) (j.cast hq.symm)) →
          ψ s = φ F y v w) := by
  haveI : IsReduced p.R := (Ideal.isRadical_iff_quotient_reduced _).1 p.rad
  have hopen : IsOpen ((frPtF z) ⁻¹' U : Set (Sp p.R)) := hU.isOpen.preimage (frPtF z).continuous
  have hclosed : IsOpen ((frPtF z) ⁻¹' Uᶜ : Set (Sp p.R)) :=
    hU.isClosed.isOpen_compl.preimage (frPtF z).continuous

  obtain ⟨e, he⟩ := glue_rel p.R (fun F _ ψ r => (¬ Set.range (fpt z ψ) ⊆ U → r = 0) ∧ (Set.range (fpt z ψ) ⊆ U → r = 1))
    (fun F _ ψ r r' h h' => by
      by_cases hr : Set.range (fpt z ψ) ⊆ U
      · rw [h.2 hr, h'.2 hr]
      · rw [h.1 hr, h'.1 hr])
    (fun q => by
      by_cases hx : (frPtF z) (show Sp p.R from q) ∈ U
      · obtain ⟨g, hg, h⟩ := exists_basic _ hopen q hx
        refine ⟨g, g, hg, fun F _ ψ h0 => ⟨fun hr => ?_, fun _ => div_self h0⟩⟩
        exact absurd ((range_fpt_subset_iff z ψ U).2 (h _ h0)) hr
      · obtain ⟨g, hg, h⟩ := exists_basic _ hclosed q hx
        refine ⟨g, 0, hg, fun F _ ψ h0 => ⟨fun _ => by simp, fun hr => ?_⟩⟩
        exact absurd ((range_fpt_subset_iff z ψ U).1 hr) (h _ h0))
  obtain ⟨s, hs⟩ := glue_rel p.R (fun F _ ψ r => (¬ Set.range (fpt z ψ) ⊆ U → r = 0) ∧
      (Set.range (fpt z ψ) ⊆ U → ∀ (v : Vecs (fpt z ψ) D.p) (w : Vecs (fpt z ψ) D.q),
        (∀ i, (v i).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u τ (i.cast hp.symm)) →
        (∀ j, (w j).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u (ComplexEmbedding.conjugate τ) (j.cast hq.symm)) →
        r = φ F (fpt z ψ) v w))
    (fun F _ ψ r r' h h' => by
      by_cases hr : Set.range (fpt z ψ) ⊆ U
      · obtain ⟨v, w, ev, ew, -⟩ := GlobalTheory.T.frame_point_vectors E H D l Xo c τ p.R z F ψ (fpt z ψ) hp hq (fpt_under z ψ) (fpt_snd z ψ)
        rw [h.2 hr v w ev ew, h'.2 hr v w ev ew]
      · rw [h.1 hr, h'.1 hr])
    (fun q => by
      by_cases hx : (frPtF z) (show Sp p.R from q) ∈ U
      · have hr₀ : Set.range (fpt z (algebraMap p.R q.asIdeal.ResidueField)) ⊆ U := by
          rw [range_fpt_subset_iff, kerPt_residue]; exact hx
        obtain ⟨g, a, h0, h⟩ := GlobalTheory.T.flat_model_torus_ring E H D l Xo c U τ O β Y Z φ hτ hU hl hf p z q.asIdeal.ResidueField
          (algebraMap p.R _) _ (fpt_under z _) (fpt_snd z _) hr₀
        refine ⟨g, a, fun hg => h0 ?_, fun F _ ψ hg => ?_⟩
        · have : g ∈ RingHom.ker (algebraMap p.R q.asIdeal.ResidueField) := by
            rwa [Ideal.ker_algebraMap_residueField]
          exact this
        · obtain ⟨hr, hv⟩ := h F ψ (fpt z ψ) (fpt_under z ψ) (fpt_snd z ψ) hg
          refine ⟨fun hn => absurd hr hn, fun _ v w ev ew => ?_⟩
          rw [hv v w hp hq ev ew]
          field_simp
      · obtain ⟨g, hg, h⟩ := exists_basic _ hclosed q hx
        refine ⟨g, 0, hg, fun F _ ψ h0 => ⟨fun _ => by simp, fun hr => ?_⟩⟩
        exact absurd ((range_fpt_subset_iff z ψ U).1 hr) (h _ h0))
  refine ⟨s, e, fun F _ ψ y h1 h2 => ?_⟩
  obtain rfl := eq_fpt z ψ h1 h2
  refine ⟨fun hr => ⟨(he F ψ).1 hr, (hs F ψ).1 hr⟩, fun hr => ⟨(he F ψ).2 hr, fun v w hp' hq' ev ew => ?_⟩⟩
  exact (hs F ψ).2 hr v w ev ew
end GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
