-- Prove2me | solution 1 for GlobalTheory.ArcDataDescent.exists_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:10:31.789116+00:00
-- url     : https://prove2.me/submissions/2bdaac43-a83a-446e-a966-f6c2bf259de6

import Mathlib
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_85.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWitOfPull
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcDataSpecialiseAtUniformiser
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_ArcDataDescent_jFK_comm
import Theorems.hex_0f.hex_4b.Thm_GlobalTheory_ArcDataDescent_pmaps_of_isPullGtF
import Theorems.hex_ab.hex_2a.Thm_P2M_GlobalTheory_ArcDataDescent_pmaps_psi__8b62b1f848ed
import Theorems.hex_b1.hex_c0.Thm_GlobalTheory_ArcDataDescent_act_proj
import Theorems.hex_b1.hex_b2.Thm_GlobalTheory_ArcDataDescent_toA_down
import Theorems.hex_76.hex_60.Thm_GlobalTheory_ArcDataDescent_exists_span
import Theorems.hex_e0.hex_65.Thm_P2M_GlobalTheory_ArcDataDescent_pmaps_rig__ccffaf09721f
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5a.hex_a3.Thm_GlobalTheory_FamSpan_exists_span
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_44.hex_8e.Thm_GlobalTheory_ThetaSpecialise_PSec_cancel
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ab.hex_6a.Thm_GlobalTheory_exists_qk_pull_equiv
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_23.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRel_transfer
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcDataDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b}
  {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] {I : Ideal R} {I' : Ideal V} {f : O' →+* R} {u : R}
  {χ : Sp R ⟶ Y.X} {t : SAB H (Sp R)} {g : R →+* V}
set_option maxHeartbeats 3200000
namespace GlobalTheory.ArcDataDescent
theorem _root_.solution (hL : Laws) (h2 : Laws2) (hR : AdmBase R I) (hV : AdmBase V I') (hginj : Function.Injective g)
    (m : SABMap t Y.t χ) (P : PELUnif I t) (W : ArcWit Y a I' (g.comp f) (g u) (spMap g ≫ χ)) (hD : IsPullDeg g P.D.toPre W.P.D.toPre)
    (bc : W.t.G ≅ (Over.pullback (specOf g)).obj t.G) (mbc : IsMonHom bc.hom) (hPU : IsPullUnif g hD bc P.U W.P.U)
    (hm : W.m.φ = (bc.hom.left ≫ pullback.fst t.G.hom (specOf g)) ≫ m.φ)
    (el : letI := H.starRing; ∀ x, W.P.oD.onB.act x ≫ hD.e.hom =
      hD.e.hom ≫ (Over.pullback (specOf g)).map (P.oD.onB.act x))
    {S : Type} [CommRing S] [IsDomain S] {h : R →+* S} (N : DegPre S) [Module (𝓞 E) N.X]
    (oN : letI := H.starRing; N.OAct (𝓞 E)) (hN : IsPullDeg h P.D.toPre N)
    (elN : letI := H.starRing; ∀ x, oN.onB.act x ≫ hN.e.hom =
      hN.e.hom ≫ (Over.pullback (specOf h)).map (P.oD.onB.act x))
    (e : a.D₀.X ≃ₗ[𝓞 E] N.X) (hxe : ∀ y, hN.xe (e y) = hD.xe (W.e y)) (i : V →+* S) (hi : Function.Injective i)
    (hig : h = i.comp g) :
    ∃ (r : N.P.A.left ⟶ W.P.D.toPre.P.A.left)
      (he : eSec N.P.A ≫ r ≫ W.φ = spMap (h.comp f) ≫ eSec a.D₀.P.A) (w : LB.Iso N.P.L (a.D₀.P.L.pull (r ≫ W.φ))),
      r ≫ W.P.D.toPre.P.A.hom = N.P.A.hom ≫ spMap i ∧
      r ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g) =
        hN.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf h) ∧
      Match a (h.comp f) (h u) N oN (r ≫ W.φ) he w e ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing S) F]
        [Algebra (FractionRing O') F], (∀ r : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) r) =
          algebraMap (FractionRing S) F (algebraMap S (FractionRing S) (h r))) → ∀ uF : F,
        (∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) = algebraMap (FractionRing R) F (algebraMap R _ (f x))) →
        uF = algebraMap (FractionRing R) F (algebraMap R _ u) →
        ∀ yF : Sp F ⟶ Xo.XF c, yF ≫ Y.j = jFK (R := R) F ≫ jK R ≫ χ →
        ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
        ∀ (q₀ : QkPt a.D₀ F l.M) (p : QkPt P.D.toPre F l.M) (q : QkPt N F l.M) (x : TFK (R := R) F ⟶ P.A.A),
          QkExt (algebraMap _ F) (a.eta v) q₀ → q.y = hN.xe.symm p.y → IsPullGtF h hN F p.g q.g → q.y = e q₀.y →
          (∀ z, GenRel w (q.g.s (e z)) (q₀.g.s z) (uF ^ (a.be q₀.y z / l.M))) →
          x.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R) ≫ m.φ = yF ≫ (Y.oF.eta v).left ≫ Y.m.φ →
          P.ToA F l.M p x := by
  letI := H.starRing
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := W.spec
  have gD := pull_grp hD
  have gN := pull_grp hN
  have hs : spMap h = spMap i ≫ spMap g := by rw [hig, spMap_comp]
  have a₁ := fun x => act_proj hD (el x)
  have a₂ := fun x => act_proj hN (elN x)
  have c₁ := hD.c_pr
  have c₂ := hN.c_pr
  have z₁ := hD.he
  have z₂ := hN.he
  set Φ := hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g) with hΦ
  set Ψ := hN.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf h) with hΨ
  obtain ⟨r, r₁, r₂⟩ : ∃ r : N.P.A.left ⟶ W.P.D.toPre.P.A.left, r ≫ Φ = Ψ ∧
      r ≫ W.P.D.toPre.P.A.hom = N.P.A.hom ≫ spMap i :=
    ⟨gD.1.lift Ψ (N.P.A.hom ≫ spMap i) (by rw [gN.1.w, hs, Category.assoc]), gD.1.lift_fst _ _ _, gD.1.lift_snd _ _ _⟩
  have gr : IsGrpPullback N.P.A W.P.D.toPre.P.A (spMap i) r := gD.cancel (gN.congr hs r₁.symm) r₂
  have er : eSec N.P.A ≫ r = spMap i ≫ eSec W.P.D.toPre.P.A := (cubeMapOf gr).e_comm
  obtain ⟨v, gv, hv⟩ := exists_span P.D.toPre.P.isLB W.P.D.toPre.P.isLB N.P.isLB r r₁ ((isGen_iff hD.w).1 hD.w_gen)
    ((isGen_iff hN.w).1 hN.w_gen)
  have g0 := (isGen_iff W.w).1 s2
  obtain ⟨w, T⟩ := exists_comp W.P.D.toPre.P.isLB W.w v g0 gv a.D₀.P.isLB N.P.isLB
  have hs' : spMap (h.comp f) = spMap i ≫ spMap (g.comp f) := by rw [hig, ← spMap_comp]; try rfl
  have he : eSec N.P.A ≫ r ≫ W.φ = spMap (h.comp f) ≫ eSec a.D₀.P.A := by
    rw [reassoc_of% er, W.he, hs', Category.assoc]
  have cr : ∀ y, (N.c (e y)).left ≫ r = spMap i ≫ (W.P.D.toPre.c (W.e y)).left := fun y => by
    apply gD.1.hom_ext
    · rw [Category.assoc, r₁, c₂, Category.assoc, c₁, hxe, ← Category.assoc]
      exact congrArg (· ≫ _) hs
    · rw [Category.assoc, r₂, Category.assoc, Over.w, ← Category.assoc, Over.w]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  let gam : FractionRing V →+* FractionRing S :=
    IsFractionRing.lift (g := (algebraMap S (FractionRing S)).comp i) ((IsFractionRing.injective S _).comp hi)
  have hgam : ∀ x, gam (algebraMap V _ x) = algebraMap S _ (i x) := fun x => IsFractionRing.lift_algebraMap _ x
  refine ⟨r, he, w, r₂, r₁, ⟨(gr.comp s1).congr hs'.symm rfl,
    (isGen_iff w).2 (T.pgen_comp W.P.D.toPre.P.isLB g0 gv), ?_, fun x => ?_, fun y => ?_, fun F _ _ _ _ uF ha hu y => ?_⟩,
    fun F _ _ _ _ _ hF uF ha hu yF hyF v₀ hv₀ q₀ p q x e₁ h₁ h₂ e₂ e₃ e₄ => ?_⟩
  · have r₀ := (maps_iff W.w _ (fun _ => eSec a.D₀.P.A) _ W.P.D.toPre.rig a.D₀.rig (spMap (g.comp f)) _
      (rigPull_le W.φ (spMap (g.comp f)) W.he a.D₀.P.L) (fun _ => rfl)).1 s3
    have r₃ := T.pmaps_comp W.P.D.toPre.P.isLB (fun _ => er) r₀ (hv hs (fun _ => er) (pmaps_rig' hD) (pmaps_rig' hN))
    rw [← hs'] at r₃
    exact (maps_iff w _ (fun _ => eSec a.D₀.P.A) _ N.rig a.D₀.rig (spMap (h.comp f)) _
      (rigPull_le (r ≫ W.φ) (spMap (h.comp f)) he a.D₀.P.L) (fun _ => rfl)).2 r₃
  · have k : (oN.onB.act x).left ≫ r = r ≫ (W.P.oD.onB.act x).left := by
      apply gD.1.hom_ext
      · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) r₁).trans (a₂ x))).trans (((Category.assoc _ _ _).trans
          ((congrArg (r ≫ ·) (a₁ x)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) r₁)))).symm)
      · rw [Category.assoc, r₂, Category.assoc, Over.w, r₂, ← Category.assoc, Over.w]
    rw [reassoc_of% k, s4 x, Category.assoc]
  · rw [reassoc_of% (cr y), s5 y, hs', Category.assoc]
  · letI : Algebra (FractionRing V) F := ((algebraMap (FractionRing S) F).comp gam).toAlgebra
    have hF : ∀ x : V, algebraMap (FractionRing V) F (algebraMap V (FractionRing V) x) =
        algebraMap (FractionRing S) F (algebraMap S (FractionRing S) (i x)) := fun x =>
      congrArg (algebraMap (FractionRing S) F) (hgam x)
    have k := (s6 F uF (fun x => (ha x).trans (by rw [hF, hig]; rfl)) (hu.trans (by rw [hF, hig]; rfl))).1 y
    have hj := jFK_comm hF
    have hc : (jFK (R := S) F ≫ N.xK (e y)) ≫ r = 𝟙 _ ≫ jFK (R := V) F ≫ W.P.D.toPre.xK (W.e y) := by
      show (jFK (R := S) F ≫ jK S ≫ (N.c (e y)).left) ≫ r =
        𝟙 _ ≫ jFK (R := V) F ≫ jK V ≫ (W.P.D.toPre.c (W.e y)).left
      rw [Category.id_comp, Category.assoc, Category.assoc, cr, reassoc_of% hj]
    obtain ⟨G, _, G₁, G₂⟩ : ∃ (_ : Algebra (FractionRing R) F) (_ : True),
        jFK (R := V) F ≫ jK V ≫ spMap g = jFK (R := R) F ≫ jK R ∧
        jFK (R := S) F ≫ jK S ≫ spMap h = jFK (R := R) F ≫ jK R := by
      let ga : FractionRing R →+* F := IsFractionRing.lift
        (g := (algebraMap (FractionRing V) F).comp ((algebraMap V (FractionRing V)).comp g))
        ((algebraMap (FractionRing V) F).injective.comp ((IsFractionRing.injective V _).comp hginj))
      letI := ga.toAlgebra
      have k₁ : ∀ x : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) x) =
          algebraMap (FractionRing V) F (algebraMap V (FractionRing V) (g x)) := fun x =>
        IsFractionRing.lift_algebraMap _ x
      exact ⟨ga.toAlgebra, trivial, jFK_comm k₁, jFK_comm fun x => (k₁ x).trans (by rw [hF, hig]; rfl)⟩
    exact (genRel_transfer T W.P.D.toPre.P.isLB N.P.isLB (fun _ => hc) (hv (Category.id_comp _).symm (fun _ => hc)
      (pmaps_psi' hD G₁ rfl).2 (pmaps_psi' hN G₂ (hxe y)).2) _ _).1 k
  · letI : Algebra (FractionRing V) F := ((algebraMap (FractionRing S) F).comp gam).toAlgebra
    have hF₁ : ∀ x : V, algebraMap (FractionRing V) F (algebraMap V (FractionRing V) x) =
        algebraMap (FractionRing S) F (algebraMap S (FractionRing S) (i x)) := fun x =>
      congrArg (algebraMap (FractionRing S) F) (hgam x)
    have hF₂ : ∀ x : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) x) =
        algebraMap (FractionRing V) F (algebraMap V (FractionRing V) (g x)) := fun x =>
      (hF x).trans (by rw [hF₁, hig]; rfl)
    have hj := jFK_comm hF₁
    obtain ⟨τ, hτ, -⟩ := exists_qk_pull_equiv hL h2 R V g P.D.toPre W.P.D.toPre hD P.D.tau_bimult W.P.D.tau_bimult F hF₂ l.M
    obtain ⟨k₁, k₂⟩ := (hτ p _).1 rfl
    refine toA_down hL hR hV m P W hD bc mbc hPU hm F hF₂ uF ha hu yF hyF l.M (a.eta v₀) (Y.oF.eta v₀)
      (Or.inr ⟨rfl, v₀, hv₀, HEq.rfl, rfl⟩) q₀ p (τ p) x e₁ k₁ k₂ ?_ (fun z => ?_) e₄
    · rw [k₁, AddEquiv.symm_apply_eq, ← hxe, ← e₂, h₁, AddEquiv.apply_symm_apply]
    · obtain ⟨m₁, m₂⟩ := pmaps_of_isPullGtF k₂ (χ' := W.e z) rfl
      obtain ⟨n₁, n₂⟩ := pmaps_of_isPullGtF h₂ (hxe z)
      have hc : ∀ k, DegPre.gtφ N F q.g.b (e z) k ≫ r = 𝟙 _ ≫ DegPre.gtφ W.P.D.toPre F (τ p).g.b (W.e z) k := fun k => by
        have u₁ : ∀ {T : Type} [CommRing T] [IsDomain T] [Algebra (FractionRing T) F] (D : DegPre T)
            (b : TF (R := T) F ⟶ D.P.A) (x : D.X), DegPre.gtφ D F b x k ≫ D.P.A.hom = jFK (R := T) F ≫ jK T :=
          fun D b x => by fin_cases k <;> exact Over.w _
        apply gD.1.hom_ext
        · rw [Category.assoc, r₁, Category.assoc]
          exact (n₁ k).trans ((m₁ k).symm.trans (Category.id_comp _).symm)
        · rw [Category.assoc, r₂, ← Category.assoc, u₁, Category.assoc, Category.assoc, u₁, hj]
          exact (Category.id_comp _).symm
      exact (genRel_transfer T W.P.D.toPre.P.isLB N.P.isLB hc (hv (Category.id_comp _).symm hc m₂ n₂) _ _).2 (e₃ z)
end GlobalTheory.ArcDataDescent
