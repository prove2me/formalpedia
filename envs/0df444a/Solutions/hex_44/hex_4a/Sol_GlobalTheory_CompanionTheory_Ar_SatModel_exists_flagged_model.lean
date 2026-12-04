-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SatModel.exists_flagged_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:23:01.101421+00:00
-- url     : https://prove2.me/submissions/33c0953f-5d04-45cc-aaf8-3b885bdedfe7

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_ff.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelStatementHoldsStatement
import Definitions.hex_5c.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundlesStatement
import Definitions.hex_54.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBlockRefinementStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDominantHodgeStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_62.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundleStatement
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_d0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjectiveStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_38.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericCoordsDescendSubfield
import Theorems.hex_5c.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_spMap_dualMap_id
import Theorems.hex_a9.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_IsFlagVBOn_mono
import Theorems.hex_6f.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_isVBOn_of_isFlagVBOn
import Theorems.hex_ef.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_span_eq_of_isFlagVBOn
import Theorems.hex_3b.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_exists_frame_map_mkQ
import Theorems.hex_3d.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_normAt_id_elim
import Theorems.hex_e5.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_isNormalScheme_of_normalCpt
import Theorems.hex_c3.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_exists_lieModel_pull
import Theorems.hex_b9.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_lat_eq_iSup_of_char0
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_37.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_unitAt_gp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_90.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_empty
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_e3.hex_cd.Thm_GlobalTheory_T_FlagModelStatement_holds
import Theorems.hex_db.hex_36.Thm_GlobalTheory_T_lie_omega_lattice_vector_bundle
import Theorems.hex_8b.hex_db.Thm_GlobalTheory_T_segre_refine_line_bundles
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Out_proved_CubePullSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open SatModel
namespace GlobalTheory.CompanionTheory.Ar
namespace SatModel
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (X : Scheme.{0}) (ξ : Spec (CommRingCat.of Ω) ⟶ X) (f : X ⟶ Y.X) (Ω₀ : Type) [Field Ω₀] [Algebra Ω₀ Ω] (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X) (cst : c.F →+* Ω) (t : SAB H X) (m : SABMap t Y.t f) (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel t.G ξ Li) (ρ : 𝓞 E →+* Module.End Ω Li) (Li₀ : Type) [AddCommGroup Li₀] [Module Ω₀ Li₀] (M₀ : LieModel Y.t.G ξ₀ Li₀) (j : Li₀ →+ Li) (V₀ : CMType H ⊕ CMType H → Submodule Ω₀ Li₀) (b : ∀ s, Fin (labelRk D s) → Li) (d : ℕ)
    (hall : ∀ q : X, genPt ξ ⤳ q) (htie : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩))
    (hint : ∀ q : Cpt ξ, (∀ r : ℕ, r.Prime → ¬ InFibre ξ r q) → IsIntegrallyClosed (regAt ξ q))
    (hgen₀ : IsCptGen ξ₀) (hdom : GlobalTheory.CompanionTheory.Ar.Dominates ξ ξ₀ f (algebraMap Ω₀ Ω))
    (hcst : ξ ≫ f ≫ Y.s = spMap (cst.comp (algebraMap (𝓞 c.F) c.F))) (hact : M.IsActOf t.act.act ρ)
    (hj : ∀ e, (M.pt (j e)).left ≫ m.φ = spMap (dualMap (algebraMap Ω₀ Ω)) ≫ (M₀.pt e).left)
    (hV₀ : ∀ s e, e ∈ V₀ s ↔ j e ∈ eigSp ρ (cst.comp (labelEmb c s)))
    (hgf : IsGenericFlag (Ω' := Ω) j V₀ b d)
    (hfl : ∀ s, (M.eigLat ρ (cst.comp (labelEmb c s))).IsFlagVBOn {q | ∀ r : ℕ, r.Prime → ¬ InFibre ξ r q} (b s)) :
    ∃ (K' : Type) (_ : Fintype K') (J' : K' → Type) (_ : ∀ k, Fintype (J' k)) (y' : (Σ k, J' k) → Ω) (bk : K → K') (bx : ∀ k, J k ≃ J' (bk k)) (𝔐 : HodgeCpt Y ∅ y') (g : 𝔐.X ⟶ X) (Fl : 𝔐.Flag), Function.Injective bk ∧ (∀ k a, y' ⟨bk k, bx k a⟩ = y ⟨k, a⟩) ∧ 𝔐.ξ ≫ g = ξ ∧ 𝔐.f = g ≫ f ∧ genPt 𝔐.ξ₀ = genPt ξ₀ ∧ Fl.deg = d ∧ (∀ s i, (𝔐.M.pt (Fl.b s i)).left ≫ 𝔐.m.φ = (M.pt (b s i)).left ≫ m.φ) ∧ (∀ q' : Cpt 𝔐.ξ, (∀ r : ℕ, r.Prime → ¬ InFibre 𝔐.ξ r q') → ∀ h : genPt ξ ⤳ g q'.1, regAt 𝔐.ξ q' = regAt ξ ⟨g q'.1, h⟩) ∧ ∀ q₁ q₂ : Cpt 𝔐.ξ, (∀ r : ℕ, r.Prime → ¬ InFibre 𝔐.ξ r q₁) → g q₁.1 = g q₂.1 → q₁ = q₂ := by
  classical
  have hg : IsCptGen ξ := htie.gen
  have hvb := (GlobalTheory.T.lie_omega_lattice_vector_bundle X Ω ξ t.G Li M hg t.semi.smooth).1
  obtain ⟨c₀, u, hc₀, hsemi, hjc, hbind, -⟩ := id hgf

  have hgp : Flat.ZLat.gp ξ ∈ {q : Cpt ξ | ∀ r : ℕ, r.Prime → ¬ InFibre ξ r q} := by
    intro r hr hn
    exact hn (Flat.ZLat.unitAt_gp hg (Nat.cast_ne_zero.2 hr.ne_zero))
  have hspan : ∀ s, Submodule.span Ω (Set.range (b s)) = eigSp ρ (cst.comp (labelEmb c s)) := fun s =>
    span_eq_of_isFlagVBOn hg hvb hgp (hfl s)

  let x : ((k : K) → J k) → Ω := fun c' => ∏ k, y ⟨k, c' k⟩
  have hover : ξ ≫ (specZIsTerminal.from X) = Spec.map (CommRingCat.ofHom (algebraMap ℤ Ω)) := specZIsTerminal.hom_ext _ _
  have hw : ∃ l, x l ≠ 0 := by
    obtain ⟨l, hl⟩ := htie.cover (Flat.ZLat.gp ξ)
    exact ⟨l, hl.1⟩
  obtain ⟨κ', _, y0, M', g, hd, hN, hch, hflag, -, hnorm⟩ := GlobalTheory.T.FlagModelStatement_holds ℤ Ω ((k : K) → J k) x
    (PModel.mk X ξ (specZIsTerminal.from X) hover hall htie) Unit (fun _ => (k : K) → J k) (fun _ => x)
    (CMType H ⊕ CMType H) Li (fun _ => M.lat) (fun _ => Module.finrank Ω Li) (labelRk D) (fun _ => ⊤) b
    (fun _ => hw) (fun _ => hvb) hbind (fun _ _ => trivial)
  have hd' : GlobalTheory.CompanionTheory.Ar.Dominates M'.ξ ξ g (RingHom.id Ω) := hd
  have hξ : M'.ξ ≫ g = ξ := by
    have : M'.ξ ≫ g = Spec.map (CommRingCat.ofHom (RingHom.id Ω)) ≫ ξ := hd'
    rw [this]
    simp
  have hg' : IsCptGen M'.ξ := M'.tie.gen
  obtain ⟨K₁, _, J₁, _, y₁, bk, bx, -, hbk, hy₁, tie₁, -⟩ := GlobalTheory.T.segre_refine_line_bundles ℤ Ω κ' y0 M' K J y Empty Empty.elim
    (hch ()) (fun a => a.elim)
  obtain ⟨t', ⟨m₁⟩⟩ : ∃ t' : SAB H M'.X, Nonempty (SABMap t' t g) := by
    obtain ⟨_, _, _, _, _, m₁, -⟩ := sabPull Out.proved_CubePullSt g t
    exact ⟨_, ⟨m₁⟩⟩
  obtain ⟨n, hn⟩ := sabComp pullCubComp E H Y.X X M'.X Y.t t t' f g m m₁
  obtain ⟨Ml, hMl, hlat, hactl⟩ := exists_lieModel_pull t t' g m₁ M'.ξ M ρ hg hg' hd' hact
  have hsub : ∀ s, (Ml.eigLat ρ (cst.comp (labelEmb c s))).IsFlagVBOn Set.univ (b s) := by
    intro s
    have h := hflag s
    rw [hspan s, ← hlat] at h
    exact h
  have hNs : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M'.X := isNormalScheme_of_normalCpt hg' M'.all hN
  have hpatch : ∀ (L₀ : Lat M'.ξ Li) (Lp : ℕ → Lat M'.ξ Li), Lat.patch ∅ L₀ Lp = L₀ := Lat.patch_empty
  let 𝔐 : HodgeCpt Y ∅ y₁ :=
    { X := M'.X
      ξ := M'.ξ
      all := M'.all
      tie := tie₁
      normal := hNs
      f := g ≫ f
      Ω₀ := Ω₀
      ξ₀ := ξ₀
      gen₀ := hgen₀
      cst := cst
      cst_over := by
        have e : M'.ξ ≫ (g ≫ f) ≫ Y.s = (M'.ξ ≫ g) ≫ f ≫ Y.s := by simp only [Category.assoc]
        exact e.trans (by rw [hξ]; exact hcst)
      fn := algebraMap Ω₀ Ω
      fn_over := by
        have e : M'.ξ ≫ g ≫ f = (M'.ξ ≫ g) ≫ f := by simp only [Category.assoc]
        exact e.trans (by rw [hξ]; exact hdom)
      t := t'
      m := n
      Li := Li
      M := Ml
      ρ := ρ
      act := hactl
      S_prime := by simp
      R := fun _ => 0
      R_ge := by simp
      tors := by simp
      vb := fun s => by
        rw [hpatch]
        have h := isVBOn_of_isFlagVBOn (hsub s)
        rw [hspan s] at h
        exact h }
  have hV : ∀ s, 𝔐.V s = 𝔐.dR s := fun s => hpatch _ _
  let Fl : 𝔐.Flag :=
    { b := b
      sub := fun s => by
        rw [hV s]
        exact hsub s
      Li₀ := Li₀
      M₀ := M₀
      j := j
      j_pt := fun e => by
        show (Ml.pt (j e)).left ≫ n.φ = spMap (dualMap (algebraMap Ω₀ Ω)) ≫ (M₀.pt e).left
        rw [hn, ← Category.assoc, hMl, spMap_dualMap_id, Category.id_comp]
        exact hj e
      V₀ := V₀
      V₀_mem := hV₀
      deg := d
      generic := by
        have e : (algebraMap Ω₀ Ω).toAlgebra = ‹Algebra Ω₀ Ω› := Algebra.algebra_ext _ _ fun _ => rfl
        show letI := (algebraMap Ω₀ Ω).toAlgebra; IsGenericFlag (Ω' := Ω) j V₀ b d
        rw [e]
        exact hgf }
  obtain ⟨hind, hsum⟩ := lat_eq_iSup_of_char0 c t ξ hg cst M ρ hact hint
  have hnormAt : ∀ p : Cpt ξ, (∀ r : ℕ, r.Prime → ¬ InFibre ξ r p) → NormAt M'.ξ g (RingHom.id Ω) p := by
    intro p hp
    refine hnorm p (fun _ => htie.cover p) fun σ n => ?_
    exact exists_frame_map_mkQ hind (hsum p hp) b
      (fun s => IsFlagVBOn_mono (hfl s) (Set.singleton_subset_iff.2 hp)) σ n
  have hdown : ∀ (q : Cpt M'.ξ), (∀ r : ℕ, r.Prime → ¬ InFibre M'.ξ r q) → ∀ h : genPt ξ ⤳ g q.1,
      ∀ r : ℕ, r.Prime → ¬ InFibre ξ r ⟨g q.1, h⟩ := by
    intro q hq h r hr hn
    obtain ⟨h', -, h2⟩ := RegAtDom.regAt_dominates X Ω ξ M'.X Ω M'.ξ g (RingHom.id Ω) hd' q
    exact hn (h2 hg' _ (natCast_mem _ r) (not_not.1 (hq r hr)))
  refine ⟨K₁, inferInstance, J₁, inferInstance, y₁, bk, bx, 𝔐, g, Fl, hbk, hy₁, hξ, rfl, rfl, rfl, fun s i => ?_, ?_, ?_⟩
  · show (Ml.pt (b s i)).left ≫ n.φ = _
    rw [hn, ← Category.assoc, hMl, spMap_dualMap_id, Category.id_comp]
  · intro q hq h
    exact (normAt_id_elim hg (hint _ (hdown q hq h)) (hnormAt _ (hdown q hq h))).1 q rfl
  · intro q₁ q₂ hq e
    obtain ⟨h, -⟩ := RegAtDom.regAt_dominates X Ω ξ M'.X Ω M'.ξ g (RingHom.id Ω) hd' q₁
    exact (normAt_id_elim hg (hint _ (hdown q₁ hq h)) (hnormAt _ (hdown q₁ hq h))).2 q₁ q₂ rfl e.symm
end SatModel
end GlobalTheory.CompanionTheory.Ar
