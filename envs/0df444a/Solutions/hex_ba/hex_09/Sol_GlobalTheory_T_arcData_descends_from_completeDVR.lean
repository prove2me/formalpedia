-- Prove2me | solution 1 for GlobalTheory.T.arcData_descends_from_completeDVR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:13:11.517681+00:00
-- url     : https://prove2.me/submissions/0c959a04-747d-4782-911b-8d6a1fbd5b82

import Mathlib
import Definitions.hex_5c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataDescendsFromCompleteDVR
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_08.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataDescendsFromCompleteDVRStatement
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Theorems.hex_b1.hex_c0.Thm_GlobalTheory_ArcDataDescent_act_proj
import Theorems.hex_fc.hex_b2.Thm_GlobalTheory_ArcDataDescent_exists_common_field
import Theorems.hex_53.hex_1c.Thm_GlobalTheory_ArcDataDescent_exists_desc_pol
import Theorems.hex_b1.hex_64.Thm_GlobalTheory_ArcDataDescent_exists_genericPt
import Theorems.hex_bc.hex_34.Thm_GlobalTheory_ArcDataDescent_exists_match
import Theorems.hex_f4.hex_30.Thm_GlobalTheory_ArcDataDescent_exists_pelUnif_pull
import Theorems.hex_14.hex_ed.Thm_GlobalTheory_ArcDataDescent_ext_of_injective
import Theorems.hex_e0.hex_b6.Thm_GlobalTheory_ArcDataDescent_genRel_congr
import Theorems.hex_95.hex_af.Thm_GlobalTheory_ArcDataDescent_genRel_pull_iff
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_ArcDataDescent_jFK_comm
import Theorems.hex_0f.hex_4b.Thm_GlobalTheory_ArcDataDescent_pmaps_of_isPullGtF
import Theorems.hex_b1.hex_b2.Thm_GlobalTheory_ArcDataDescent_toA_down
import Theorems.hex_df.hex_f3.Thm_GlobalTheory_ArcSpecialise_qkExt_trans
import Theorems.hex_3a.hex_08.Thm_GlobalTheory_ArcTransport_base_comm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_ArcTransport_pushF_mul
import Theorems.hex_87.hex_35.Thm_GlobalTheory_ConjIdeal_fix_torsion_of_fix_conj_rel
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_DegPull_exists_isPullDeg
import Theorems.hex_43.hex_75.Thm_GlobalTheory_MatchRigid_IsTransport_b_comp
import Theorems.hex_89.hex_b3.Thm_GlobalTheory_MatchRigid_aut_eq_id
import Theorems.hex_21.hex_81.Thm_GlobalTheory_MatchRigid_exists_equiv
import Theorems.hex_8a.hex_e9.Thm_GlobalTheory_MatchRigid_exists_rt_zeta
import Theorems.hex_3a.hex_82.Thm_GlobalTheory_MatchRigid_g_eq_of_equiv
import Theorems.hex_5c.hex_db.Thm_GlobalTheory_MatchRigid_lattice_eq
import Theorems.hex_7c.hex_37.Thm_GlobalTheory_TauPull_tauBimult_pull
import Theorems.hex_cd.hex_cb.Thm_GlobalTheory_ThetaRep_eq_one_of_weilIs
import Theorems.hex_c3.hex_01.Thm_GlobalTheory_TorsionExt_qkToAkU_iff_of_qkExt
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_0a.hex_24.Thm_GlobalTheory_TorusExt_exists_qkPt_of_torsion
import Theorems.hex_60.hex_b8.Thm_GlobalTheory_Unif_RigidifyIso_exists_rigidified_iso
import Theorems.hex_38.hex_47.Thm_GlobalTheory_WitnessMove_exists_wit
import Theorems.hex_c2.hex_ec.Thm_GlobalTheory_exists_iso_pull_cancel
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_exists_oAct_of_isPullDeg
import Theorems.hex_ab.hex_6a.Thm_GlobalTheory_exists_qk_pull_equiv
import Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
import Theorems.hex_9e.hex_ce.Thm_GlobalTheory_weilIs_iso_iff
import Theorems.hex_6c.hex_9c.Thm_GlobalTheory_weilIs_rosati_iff
import Theorems.hex_47.hex_8f.Thm_P2M_GlobalTheory_ArcDataDescent_gt__ext_448428a22a44
import Theorems.hex_ab.hex_2a.Thm_P2M_GlobalTheory_ArcDataDescent_pmaps_psi__8b62b1f848ed
import Theorems.hex_e0.hex_65.Thm_P2M_GlobalTheory_ArcDataDescent_pmaps_rig__ccffaf09721f
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_69.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_hasArcData_iff
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_23.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRel_transfer
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_84.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qkPullExists
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.MatchRigid
theorem fix_torsion (hL : Laws) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) {F : Type} [Field F]
    [IsAlgClosed F] (t : Sp F ⟶ S) {M : ℕ} (hF : (M : F) ≠ 0) {O : Type} [CommRing O] [StarRing O] (o : P.OAct O)
    (bar : O ≃+* O) (hbar : ∀ a, star a = bar a) (I : Ideal O) (hsup : I ⊔ I.map bar = ⊤)
    (hIJ : I * I.map bar ≤ Ideal.span {(M : O)}) (θ : P.A ≅ P.A)
    [IsMonHom θ.hom] (w : LB.Iso P.L (P.L.pull θ.hom.left)) (hw : w.IsGen)
    (hact : ∀ a, o.act a ≫ θ.hom = θ.hom ≫ o.act a)
    (hfix : ∀ a ∈ I.map bar, ∀ x : Over.mk t ⟶ P.A, x ^ M = 1 → (x ≫ o.act a) ≫ θ.hom = x ≫ o.act a)
    (x : Over.mk t ⟶ P.A) (hx : x ^ M = 1) : x ≫ θ.hom = x := by
  have := o.hom
  have hW := hL.weil S P M (Over.mk t)
  refine ConjIdeal.fix_torsion_of_fix_conj_rel bar I hsup M hIJ (A := Γ((Over.mk t).left, ⊤)ˣ)
    (fun a => IsMonHom.monoidHom (o.act a) (Over.mk t)) (fun x => ?_) (fun a b x => ?_) (fun a b x => ?_)
    (fun x y c => WeilIs P.A P.L M x y c) hW.1 (fun x x' y c c' _ _ _ => hW.2.1 x x' y c c')
    (fun x hx h => ThetaRep.eq_one_of_weilIs hL P t hF x hx h) (fun a x y c hx hy h => ?_)
    (IsMonHom.monoidHom θ.hom (Over.mk t)) (fun a x _ => ?_) (fun x y c hx hy h => ?_) hfix x hx
  · show x ≫ o.act 1 = x
    rw [o.map_one, Category.comp_id]
  · show x ≫ o.act (a + b) = (x ≫ o.act a) * (x ≫ o.act b)
    rw [o.map_add, ← MonObj.comp_mul]
    rfl
  · show x ≫ o.act (a * b) = (x ≫ o.act b) ≫ o.act a
    rw [o.map_mul, Category.assoc]
  · refine (weilIs_rosati_iff hL.globalFns hL.cube P _ _ (o.rosati a) M x y hx hy c).2 ?_
    rw [hbar]
    exact h
  · show (x ≫ o.act a) ≫ θ.hom = (x ≫ θ.hom) ≫ o.act a
    rw [Category.assoc, hact, Category.assoc]
  · exact (weilIs_iso_iff hL.globalFns hL.cube P P θ w hw M x y hx hy c).2 h
end GlobalTheory.MatchRigid
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.MatchRigid
section Rigid
open ArcTransport hiding IsTransport exists_transport
open TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
  {a : ArcIn D l β O' b} {R : Type} [CommRing R] [IsDomain R] {f : O' →+* R} {u : R}
  {P : DegPre R} [Module (𝓞 E) P.X] {oP : letI := H.starRing; P.OAct (𝓞 E)}
  {φ₁ φ₂ : P.P.A.left ⟶ a.D₀.P.A.left} {he₁ : eSec P.P.A ≫ φ₁ = spMap f ≫ eSec a.D₀.P.A}
  {he₂ : eSec P.P.A ≫ φ₂ = spMap f ≫ eSec a.D₀.P.A}
  {w₁ : LB.Iso P.P.L (a.D₀.P.L.pull φ₁)} {w₂ : LB.Iso P.P.L (a.D₀.P.L.pull φ₂)} {e₁ e₂ : a.D₀.X ≃ₗ[𝓞 E] P.X}
  {F : Type} [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing O') F] {uF : F}
  (hP : P.TauBimult) (W₁ : Match a f u P oP φ₁ he₁ w₁ e₁) (W₂ : Match a f u P oP φ₂ he₂ w₂ e₂)
  (hF : ∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) = algebraMap (FractionRing R) F (algebraMap R _ (f x)))
  (hu : uF = algebraMap (FractionRing R) F (algebraMap R _ u))
  (hrz : ∃ r z : O, ((β r : c.F) : ℂ) = H.rt0 ∧ ((β z : c.F) : ℂ) = zeta l.A)
  (hlev : ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∀ (q₀ : QkPt a.D₀ F l.M)
    (q₁ q₂ : QkPt P F l.M), QkExt (algebraMap _ F) (a.eta v) q₀ → IsTransport a w₁ e₁ uF q₀ q₁ →
      IsTransport a w₂ e₂ uF q₀ q₂ → QkPt.Equiv P F q₁ q₂)
include hP W₁ W₂ hF hu hrz hlev
theorem map_eq [IsNoetherianRing R] (hL : Laws) (hM : (l.M : F) ≠ 0) : φ₁ = φ₂ := by
  letI := H.starRing
  have h₀ : l.M ≠ 0 := (lt_of_lt_of_le three_pos l.three_le).ne'
  obtain ⟨p₁, g₁, -, a₁, -, -⟩ := id W₁
  obtain ⟨p₂, g₂, -, a₂, -, -⟩ := id W₂
  obtain ⟨θ, hθ, hφ⟩ := grpPullback_iso p₁ p₂
  obtain ⟨wθ, -, hg, -, -⟩ := exists_iso_pull_cancel a.D₀.P.isLB P.P.isLB P.P.isLB hφ w₁ w₂ g₁ g₂
  have hact : ∀ x, oP.onB.act x ≫ θ.hom = θ.hom ≫ oP.onB.act x := fun x => by
    apply Over.OverMorphism.ext
    apply p₂.1.hom_ext
    · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hφ, a₁, a₂, ← Category.assoc, hφ]
    · rw [Over.w, Over.w]
  let j : R →+* F := (algebraMap (FractionRing R) F).comp (algebraMap R _)
  have hj : Function.Injective j := (algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _)
  have : IsDominant (spMap j) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical j).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot j).1 hj]; exact bot_le)⟩
  have : IsDominant (jFK (R := R) F ≫ jK R) := by
    rw [show jFK (R := R) F ≫ jK R = spMap j from (spMap_comp _ _).symm]
    exact this
  have hT := base_comm hF
  have key : θ.hom = 𝟙 _ := by
    refine aut_eq_id hL P.P (jFK (R := R) F ≫ jK R) l.three_le hM θ wθ hg
      (fix_torsion hL P.P _ hM oP.onB H.bar (fun _ => rfl) l.Mb l.coprime l.prod.le θ wθ hg hact fun x hx y hy => ?_)
    let Φ : (TF (R := R) F ⟶ P.P.A) →* (TF (R := O') F ⟶ a.D₀.P.A) := MonoidHom.mk' (pushF p₁ hT) (pushF_mul p₁ hT)
    obtain ⟨p, hp, hb⟩ := exists_qkPt_of_torsion a.bimult h₀ (b := Φ y) (by rw [← map_pow, hy, map_one])
    obtain ⟨q₁, q₂, t₁, t₂, hq⟩ := exists_equiv hP W₁ W₂ hF hu hrz hlev hL.globalFns hx p
    have hy : (qkSmul a.bimult hL.globalFns a.oa x p).y = 0 := (congrArg (x • ·) hp).trans (smul_zero x)
    have hg := g_eq_of_equiv hP h₀ hq (by rw [t₁.1, hy, map_zero]) (by rw [t₂.1, hy, map_zero])
    have b₀ : (qkSmul a.bimult hL.globalFns a.oa x p).g.b.left = (y ≫ oP.onB.act x).left ≫ φ₁ := by
      refine (congrArg Over.Hom.left (gtSmul_b hL.globalFns a.oa x p.g)).trans ?_
      rw [hb, Over.comp_left, Over.comp_left, Category.assoc, a₁, ← Category.assoc]
      rfl
    have b₁ : q₁.g.b.left = (y ≫ oP.onB.act x).left :=
      p₁.1.hom_ext (t₁.b_comp.trans b₀) (by rw [Over.w, Over.w])
    refine Over.OverMorphism.ext (p₂.1.hom_ext ?_ (by rw [Over.w, Over.w]))
    rw [Over.comp_left, Category.assoc, hφ, ← b₀, ← t₂.b_comp, hg, b₁]
  rw [← hφ, key, Over.id_left, Category.id_comp]
end Rigid
end GlobalTheory.MatchRigid
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.MatchRigid
theorem rigid : Laws → Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l) (W₀ : ValuationSubring ℂ) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b) (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (f : O' →+* R) (u : R), Function.Injective f → ∀ (P : DegPre R) [Module (𝓞 E) P.X] (oP : letI := H.starRing; P.OAct (𝓞 E)) (φ₁ φ₂ : P.P.A.left ⟶ a.D₀.P.A.left) (he₁ : eSec P.P.A ≫ φ₁ = spMap f ≫ eSec a.D₀.P.A) (he₂ : eSec P.P.A ≫ φ₂ = spMap f ≫ eSec a.D₀.P.A) (w₁ : LB.Iso P.P.L (a.D₀.P.L.pull φ₁)) (w₂ : LB.Iso P.P.L (a.D₀.P.L.pull φ₂)) (e₁ e₂ : a.D₀.X ≃ₗ[𝓞 E] P.X), P.TauBimult → Match a f u P oP φ₁ he₁ w₁ e₁ → Match a f u P oP φ₂ he₂ w₂ e₂ → (∀ y, a.be (e₁.symm y) (e₁.symm y) = a.be (e₂.symm y) (e₂.symm y)) → (∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing O') F] (uF : F), (∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) = algebraMap (FractionRing R) F (algebraMap R _ (f x))) → uF = algebraMap (FractionRing R) F (algebraMap R _ u) → ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∀ (q₀ : QkPt a.D₀ F l.M) (q₁ q₂ : QkPt P F l.M), QkExt (algebraMap _ F) (a.eta v) q₀ → q₁.y = e₁ q₀.y → q₂.y = e₂ q₀.y → (∀ z, GenRel w₁ (q₁.g.s (e₁ z)) (q₀.g.s z) (uF ^ (a.be q₀.y z / l.M))) → (∀ z, GenRel w₂ (q₂.g.s (e₂ z)) (q₀.g.s z) (uF ^ (a.be q₀.y z / l.M))) → QkPt.Equiv P F q₁ q₂) → φ₁ = φ₂ ∧ e₁ = e₂ ∧ HEq w₁ w₂ := by
  intro hL _ E _ _ _ H D l c W₀ O' _ _ _ b a R _ _ _ f u hf P _ oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ hP W₁ W₂ hbe hlev
  let F := AlgebraicClosure (FractionRing R)
  let g : O' →+* F := ((algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))).comp f
  have hg : Function.Injective g :=
    ((algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _)).comp hf
  letI : Algebra (FractionRing O') F := (IsFractionRing.lift (K := FractionRing O') hg).toAlgebra
  have hF : ∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) =
      algebraMap (FractionRing R) F (algebraMap R _ (f x)) :=
    fun x => IsFractionRing.lift_algebraMap (K := FractionRing O') hg x
  have hM : (l.M : F) ≠ 0 := by
    rw [← map_natCast g, map_ne_zero_iff g hg]
    exact Nat.cast_ne_zero.2 (lt_of_lt_of_le three_pos l.three_le).ne'
  have hl := fun v hv q₀ q₁ q₂ hq (t₁ : IsTransport a w₁ e₁ _ q₀ q₁) (t₂ : IsTransport a w₂ e₂ _ q₀ q₂) =>
    hlev F _ hF rfl v hv q₀ q₁ q₂ hq t₁.1 t₂.1 t₁.2 t₂.2
  have hφ := map_eq hP W₁ W₂ hF rfl (exists_rt_zeta c W₀) hl hL hM
  refine ⟨hφ, lattice_eq hP W₁ W₂ hF rfl (exists_rt_zeta c W₀) hl hL hM hbe, ?_⟩
  subst hφ
  exact heq_of_eq (rigidified_iso_unique hL.globalFns P.P a.D₀.P.isLB φ₁ w₁ w₂ W₁.2.1 W₂.2.1 _ _ W₁.2.2.1 W₂.2.2.1)
end GlobalTheory.MatchRigid
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.ArcDataDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
  {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] {I : Ideal R} {I' : Ideal V} {f : O' →+* R} {u : R}
  {χ : Sp R ⟶ Y.X} {t : SAB H (Sp R)} {g : R →+* V}
set_option maxHeartbeats 3200000
theorem agree (hL : Laws) (h2 : Laws2) (h5 : Laws5) (hR : AdmBase R I) (hV : AdmBase V I') (hf : Function.Injective f)
    (hg : Function.Injective g) (y : Sp (FractionRing R) ⟶ Xo.XF c) (hy : y ≫ Y.j = jK R ≫ χ) (m : SABMap t Y.t χ)
    (P : PELUnif I t) (hT : P.TorsionIso) (W : ArcWit Y a I' (g.comp f) (g u) (spMap g ≫ χ))
    (hD : IsPullDeg g P.D.toPre W.P.D.toPre)
    (bc : W.t.G ≅ (Over.pullback (specOf g)).obj t.G) (mbc : IsMonHom bc.hom) (hPU : IsPullUnif g hD bc P.U W.P.U)
    (hm : W.m.φ = (bc.hom.left ≫ pullback.fst t.G.hom (specOf g)) ≫ m.φ)
    (xl : ∀ (x : 𝓞 E) y, hD.xe (x • y) = x • hD.xe y)
    (el : letI := H.starRing; ∀ x, W.P.oD.onB.act x ≫ hD.e.hom =
      hD.e.hom ≫ (Over.pullback (specOf g)).map (P.oD.onB.act x))
    (S : Type) [Field S] (i₁ i₂ : V →+* S) (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (x₁ x₂ : Sp S ⟶ W.P.D.toPre.P.A.left) (hx₁ : x₁ ≫ W.P.D.toPre.P.A.hom = spMap i₁)
    (hx₂ : x₂ ≫ W.P.D.toPre.P.A.hom = spMap i₂)
    (hx : x₁ ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g) =
      x₂ ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g)) : x₁ ≫ W.φ = x₂ ≫ W.φ := by
  letI := H.starRing
  have gD := pull_grp hD
  have k₀ : ∀ (x : Sp S ⟶ W.P.D.toPre.P.A.left) (i : V →+* S), x ≫ W.P.D.toPre.P.A.hom = spMap i →
      (x ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g)) ≫ P.D.toPre.P.A.hom = spMap (i.comp g) :=
    fun x i e => by rw [Category.assoc, gD.1.w, reassoc_of% e, spMap_comp]
  obtain ⟨h, e₁⟩ : ∃ h : R →+* S, h = i₁.comp g := ⟨_, rfl⟩
  have e₂ : h = i₂.comp g := e₁.trans (congrArg (fun q => q.hom)
    (Spec.map_injective ((k₀ x₁ i₁ hx₁).symm.trans ((congrArg (· ≫ _) hx).trans (k₀ x₂ i₂ hx₂)))))
  have hh : Function.Injective h := by rw [e₁]; exact hi₁.comp hg
  obtain ⟨Wo, hWo, hψ⟩ := h5.psiOnExists R I hR P.D
  have hgen : (specOf h).base (genericPoint (Spec (CommRingCat.of S))) ∈ Wo := by
    have : (specOf h).base (genericPoint (Spec (CommRingCat.of S))) = genericPoint (Spec (CommRingCat.of R)) := by
      rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective h hh)
    rw [this]; exact hWo
  obtain ⟨N, hN, -⟩ := DegPull.exists_isPullDeg hL.polBaseChange R S h P.D.toPre Wo hψ hgen
  obtain ⟨modN, oN, xlN, elN⟩ := exists_oAct_of_isPullDeg hL.globalFns R S h P.D.toPre N hN (𝓞 E) P.oD
  have bN := TauPull.tauBimult_pull hL.globalFns hN P.D.tau_bimult
  let xD : W.P.D.toPre.X ≃ₗ[𝓞 E] P.D.toPre.X := { hD.xe with map_smul' := xl }
  let xN : N.X ≃ₗ[𝓞 E] P.D.toPre.X := { hN.xe with map_smul' := xlN }
  let e : a.D₀.X ≃ₗ[𝓞 E] N.X := (W.e.trans xD).trans xN.symm
  have hxe : ∀ y, hN.xe (e y) = hD.xe (W.e y) := fun y => xN.apply_symm_apply _
  obtain ⟨r₁, he₁, w₁, a₁, b₁, M₁, L₁⟩ := exists_match hL h2 hR hV hg m P W hD bc mbc hPU hm el N oN hN elN e hxe i₁ hi₁ e₁
  obtain ⟨r₂, he₂, w₂, a₂, b₂, M₂, L₂⟩ := exists_match hL h2 hR hV hg m P W hD bc mbc hPU hm el N oN hN elN e hxe i₂ hi₂ e₂
  obtain ⟨hφ, -, -⟩ := MatchRigid.rigid hL h2 E H D l c W₀ O' b a S (h.comp f) (h u) (hh.comp hf) N oN _ _ he₁ he₂ w₁ w₂ e e
    bN M₁ M₂ (fun _ => rfl) (fun F _ _ _ _ uF ha hu v hv q₀ q₁ q₂ hq₀ hy₁ hy₂ hg₁ hg₂ => by
      let ga : FractionRing R →+* F := IsFractionRing.lift
        (g := (algebraMap (FractionRing S) F).comp ((algebraMap S (FractionRing S)).comp h))
        ((algebraMap (FractionRing S) F).injective.comp ((IsFractionRing.injective S _).comp hh))
      letI := ga.toAlgebra
      have hF : ∀ x : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) x) =
          algebraMap (FractionRing S) F (algebraMap S (FractionRing S) (h x)) := fun x =>
        IsFractionRing.lift_algebraMap _ x
      obtain ⟨τ, hτ, hτ', -⟩ := exists_qk_pull_equiv hL h2 R S h P.D.toPre N hN P.D.tau_bimult bN F hF l.M
      obtain ⟨p₁, rfl⟩ := τ.surjective q₁
      obtain ⟨p₂, rfl⟩ := τ.surjective q₂
      have hyF : (jFK (R := R) F ≫ y) ≫ Y.j = jFK (R := R) F ≫ jK R ≫ χ := by rw [Category.assoc, hy]
      have hσw : (Y.oF.eta v).left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w (Y.oF.eta v)
      have hmw : Y.m.φ ≫ Y.t.G.hom = Y.oF.t.G.hom ≫ Y.jQ ≫ pullback.fst _ _ := Y.m.cart.1.w
      have hc0 : ((jFK (R := R) F ≫ y) ≫ (Y.oF.eta v).left ≫ Y.m.φ) ≫ Y.t.G.hom = (jFK (R := R) F ≫ jK R) ≫ χ := by
        simp only [Category.assoc]
        rw [hmw, reassoc_of% hσw]
        simpa only [Category.assoc, Model.j] using hyF
      obtain ⟨x, hx⟩ := exists_genericPt P (m.cart.1.lift _ _ hc0) (m.cart.1.lift_snd _ _ hc0)
      have hx' : x.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R) ≫ m.φ =
          (jFK (R := R) F ≫ y) ≫ (Y.oF.eta v).left ≫ Y.m.φ := by
        rw [reassoc_of% hx]; exact m.cart.1.lift_fst _ _ hc0
      have A₁ := L₁ F hF uF (fun x => (ha x).trans (hF _).symm) (hu.trans (hF _).symm) _ hyF v hv q₀ p₁ _ x hq₀
        ((hτ p₁ _).1 rfl).1 ((hτ p₁ _).1 rfl).2 hy₁ hg₁ hx'
      have A₂ := L₂ F hF uF (fun x => (ha x).trans (hF _).symm) (hu.trans (hF _).symm) _ hyF v hv q₀ p₂ _ x hq₀
        ((hτ p₂ _).1 rfl).1 ((hτ p₂ _).1 rfl).2 hy₂ hg₂ hx'
      obtain ⟨fn, f₁, -, f₂, -⟩ := hT F l.M (le_trans (by norm_num) l.three_le)
      exact (hτ' p₁ p₂).1 ((f₂ p₁ p₂).1 (((f₁ p₁ x).1 A₁).symm.trans ((f₁ p₂ x).1 A₂))))
  have gN := pull_grp hN
  have w₀ := (k₀ x₁ i₁ hx₁).trans ((congrArg spMap e₁.symm).trans (Category.id_comp _).symm)
  have z₁ := gN.1.lift_fst _ _ w₀
  have z₂ := gN.1.lift_snd _ _ w₀
  have c₁ : gN.1.lift _ _ w₀ ≫ r₁ = x₁ := gD.1.hom_ext (by rw [Category.assoc, b₁, z₁])
    (by rw [Category.assoc, a₁, reassoc_of% z₂, hx₁])
  have c₂ : gN.1.lift _ _ w₀ ≫ r₂ = x₂ := gD.1.hom_ext (by rw [Category.assoc, b₂, z₁, hx])
    (by rw [Category.assoc, a₂, reassoc_of% z₂, hx₂])
  rw [← c₁, Category.assoc, hφ, ← Category.assoc, c₂]
end GlobalTheory.ArcDataDescent
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.ArcDataDescent
set_option maxHeartbeats 3200000
theorem hasArcData_descends : Laws → Laws2 → Laws3 → Laws4 → Laws5 → Laws6 → HomExtSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R] (I : Ideal R) (f : O' →+* R) (u : R), AdmBase R I → I ≠ ⊤ → Function.Injective f → ∀ (χ : Sp R ⟶ Y.X) (y : Sp (FractionRing R) ⟶ Xo.XF c), y ≫ Y.j = jK R ≫ χ → ∀ (t : SAB H (Sp R)) (m : SABMap t Y.t χ) (P : PELUnif I t), P.TorsionIso → ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDvr V → ∀ g : R →+* V, Function.Injective g → I.map g ≤ IsLocalRing.maximalIdeal V → ¬ IsUnit (g u) → (∀ x, x ≠ 0 → IsUnit (g (f x))) → Y.HasArcData a (IsLocalRing.maximalIdeal V) (g.comp f) (g u) (spMap g ≫ χ) → Y.HasArcData a I f u χ := by
  intro hL h2 h3 h4 h5 h6 hH E _ _ _ H D l Xo c W₀ Y O' _ _ _ b a R _ _ _ _ I f u hR _ hf χ y hy t m P hT V _ _ _ hV g hg hI
    _ _ hA
  letI := H.starRing
  obtain ⟨hV₁, hV₂, -⟩ := hV
  have hV : AdmBase V (IsLocalRing.maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hV₂⟩
  have := hR.1
  have := hR.2.2.1
  obtain ⟨t', m₀, P', hD, bc, mbc, hPU, hm₀, xl, el⟩ :=
    exists_pelUnif_pull h3.cubePull hL.polBaseChange h4.unifBaseChange h5 hR hV t P g hg hI
  obtain ⟨m', hm'⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m m₀
  obtain ⟨W₁⟩ := (Y.hasArcData_iff a _ _ _ _).1 hA
  obtain ⟨W, rfl, k₁, k₂⟩ := WitnessMove.exists_wit h4.unifBaseChange h5 h6.unifUniq (qkPullExists hL.globalFns) hV W₁
    t' m' P'
  obtain rfl : m' = W.m := (eq_of_heq k₁).symm
  obtain rfl : P' = W.P := (eq_of_heq k₂).symm
  have hm : W.m.φ = (bc.hom.left ≫ pullback.fst t.G.hom (specOf g)) ≫ m.φ := by rw [hm', hm₀]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := W.spec
  have gD := pull_grp hD
  obtain ⟨φ, gφ, hφ, wφ⟩ := exists_desc_pol hL h2 hH f hg a.D₀.P P.D.toPre.P W.P.D.toPre.P gD s1 ⟨hD.w, hD.w_gen⟩
    ⟨W.w, s2⟩ (fun F _ _ i₁ i₂ => agree hL h2 h5 hR hV hf hg y hy m P hT W hD bc mbc hPU hm xl el F i₁ i₂)
  have he : eSec P.D.toPre.P.A ≫ φ = spMap f ≫ eSec a.D₀.P.A := (cubeMapOf gφ).e_comm
  obtain ⟨w, gw, rw'⟩ := Unif.RigidifyIso.exists_rigidified_iso _ _ (spMap f) a.D₀.P.A P.D.toPre.P.A φ he
    ⟨a.D₀.P.L, a.D₀.rig, a.D₀.P.isLB, a.D₀.rig_gen⟩ ⟨P.D.toPre.P.L, P.D.toPre.rig, P.D.toPre.P.isLB, P.D.toPre.rig_gen⟩ wφ
  have pw := (isGen_iff w).1 gw
  have pD := (isGen_iff hD.w).1 hD.w_gen
  obtain ⟨w', T⟩ := exists_comp P.D.toPre.P.isLB w hD.w pw pD a.D₀.P.isLB W.P.D.toPre.P.isLB
  have tr : ∀ {F : Type} [Field F] {K : Type} [Fintype K] {pt : K → (Sp F ⟶ W.P.D.toPre.P.A.left)}
      {pt₀ : K → (Sp F ⟶ a.D₀.P.A.left)} {ε : K → ℤ} (s : LB.Gen (LB.LinComb W.P.D.toPre.P.L pt ε))
      (s₀ : LB.Gen (LB.LinComb a.D₀.P.L pt₀ ε)) (x : F), GenRel w' s s₀ x ↔ GenRel W.w s s₀ x := by
    have r₀ := (maps_iff w _ (fun _ => eSec a.D₀.P.A) _ P.D.toPre.rig a.D₀.rig (spMap f) _
      (rigPull_le φ (spMap f) he a.D₀.P.L) (fun _ => rfl)).1 rw'
    have r₂ := T.pmaps_comp P.D.toPre.P.isLB (fun _ => hD.he) r₀ (pmaps_rig' hD)
    rw [← spMap_comp] at r₂
    have g' := (isGen_iff w').2 (T.pgen_comp P.D.toPre.P.isLB pw pD)
    have key : ∀ (ψ : W.P.D.toPre.P.A.left ⟶ a.D₀.P.A.left) (v : LB.Iso W.P.D.toPre.P.L (a.D₀.P.L.pull ψ)), ψ = W.φ →
        v.IsGen → PMaps v (K := PUnit) (fun _ => eSec W.P.D.toPre.P.A) (fun _ => eSec a.D₀.P.A) (fun _ => 1)
          W.P.D.toPre.rig a.D₀.rig (spMap (g.comp f)) →
        ∀ {F : Type} [Field F] {K : Type} [Fintype K] {pt : K → (Sp F ⟶ W.P.D.toPre.P.A.left)}
          {pt₀ : K → (Sp F ⟶ a.D₀.P.A.left)} {ε : K → ℤ} (s : LB.Gen (LB.LinComb W.P.D.toPre.P.L pt ε))
          (s₀ : LB.Gen (LB.LinComb a.D₀.P.L pt₀ ε)) (x : F), GenRel v s s₀ x ↔ GenRel W.w s s₀ x := by
      rintro _ v rfl gv pv F _ K _ pt pt₀ ε s s₀ x
      rw [rigidified_iso_unique hL.globalFns W.P.D.toPre.P a.D₀.P.isLB W.φ v W.w gv s2 _ _
        ((maps_iff v _ (fun _ => eSec a.D₀.P.A) _ W.P.D.toPre.rig a.D₀.rig (spMap (g.comp f)) _
          (rigPull_le W.φ (spMap (g.comp f)) W.he a.D₀.P.L) (fun _ => rfl)).2 pv) s3]
    intro F _ K _ pt pt₀ ε s s₀ x
    exact key _ w' hφ g' r₂ s s₀ x
  let xD : W.P.D.toPre.X ≃ₗ[𝓞 E] P.D.toPre.X := { hD.xe with map_smul' := xl }
  have := P.D.toPre.P.isAb.smooth
  have := a.D₀.P.isAb.proper
  let gam : FractionRing R →+* FractionRing V :=
    IsFractionRing.lift (g := (algebraMap V (FractionRing V)).comp g) ((IsFractionRing.injective V _).comp hg)
  have hgam : ∀ r, gam (algebraMap R _ r) = algebraMap V _ (g r) := fun r => IsFractionRing.lift_algebraMap _ r
  refine ⟨t, m, P, φ, he, w, W.e.trans xD, gφ, gw, rw', fun x => ?_, fun z => ?_, fun F _ _ _ _ uF ha hu => ?_⟩
  · refine ext_of_injective hg gD.1 a.D₀.P.A.hom ?_ ?_
    · rw [Category.assoc, gφ.1.w, ← Category.assoc, Over.w, Category.assoc, Over.w, gφ.1.w]
    · rw [← Category.assoc, ← act_proj hD (el x), Category.assoc, hφ, s4 x, ← Category.assoc, hφ]
  · refine ext_of_injective (p := 𝟙 _) (p' := 𝟙 _) hg (IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩) a.D₀.P.A.hom ?_ ?_
    · rw [Category.assoc, gφ.1.w, ← Category.assoc, Over.w, Category.assoc, Over.w]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · have k := hD.c_pr (W.e z)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) k.symm)).trans ?_
      rw [Category.assoc, hφ, s5 z, spMap_comp, Category.assoc]
  · obtain ⟨F', _, _, σ, ρ, hσρ⟩ := exists_common_field (algebraMap (FractionRing R) F) gam
    letI : Algebra (FractionRing R) F' := (σ.comp (algebraMap (FractionRing R) F)).toAlgebra
    letI : Algebra (FractionRing O') F' := (σ.comp (algebraMap (FractionRing O') F)).toAlgebra
    letI : Algebra (FractionRing V) F' := ρ.toAlgebra
    have hF : ∀ r : R, algebraMap (FractionRing R) F' (algebraMap R (FractionRing R) r) =
        algebraMap (FractionRing V) F' (algebraMap V (FractionRing V) (g r)) := fun r =>
      (RingHom.congr_fun hσρ _).trans (congrArg ρ (hgam r))
    have ha' : ∀ x, algebraMap (FractionRing O') F' (algebraMap O' _ x) =
        algebraMap (FractionRing R) F' (algebraMap R _ (f x)) := fun x => congrArg σ (ha x)
    have hu' : σ uF = algebraMap (FractionRing R) F' (algebraMap R _ u) := congrArg σ hu
    have hj := jFK_comm hF
    have jR : jFK (R := R) F' = spMap σ ≫ jFK (R := R) F := spMap_comp _ _
    have jO : jFK (R := O') F' = spMap σ ≫ jFK (R := O') F := spMap_comp _ _
    refine ⟨fun z => ?_, fun yF hyF k p₀ s hs q₀ q x e₁ e₂ e₃ e₄ => ?_⟩
    · have k := (s6 F' (σ uF) (fun x => (ha' x).trans (hF _)) (hu'.trans (hF _))).1 z
      obtain ⟨n₁, n₂⟩ := pmaps_psi' hD hj (χ' := W.e z) rfl
      have k' := (genRel_transfer T P.D.toPre.P.isLB W.P.D.toPre.P.isLB (fun _ => n₁) n₂ _ _).2 ((tr _ _ _).2 k)
      rw [← map_zpow₀] at k'
      refine (genRel_pull_iff σ w _ _ _).1 ((genRel_congr P.D.toPre.P.isLB a.D₀.P.isLB w ?_ ?_
        (DVR.pullGen_isGen _ _ _ _ (P.D.toPre.psi_gen _) _)
        (DVR.pullGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ (P.D.toPre.psi_gen _) _) _)
        (DVR.pullGen_isGen _ _ _ _ (a.D₀.psi_gen _) _)
        (DVR.pullGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ (a.D₀.psi_gen _) _) _)
        (fun p J hJ => ?_) (fun p J hJ => ?_) _).1 k')
      · exact funext fun _ => (congrArg (· ≫ _) jR).trans (Category.assoc _ _ _)
      · exact funext fun _ => (congrArg (· ≫ _) jO).trans (Category.assoc _ _ _)
      · refine (val_pull hJ _ _ _).trans (Eq.trans ?_ ((val_pull hJ _ _ _).trans (val_pull hJ _ _ _)).symm)
        exact congrArg (fun r => val (P.D.toPre.psi (hD.xe (W.e z))) r p J)
          ((congrArg (𝟙 _ ≫ ·) jR).trans (Category.assoc _ _ _).symm)
      · refine (val_pull hJ _ _ _).trans (Eq.trans ?_ ((val_pull hJ _ _ _).trans (val_pull hJ _ _ _)).symm)
        exact congrArg (fun r => val (a.D₀.psi z) r p J) ((congrArg (𝟙 _ ≫ ·) jO).trans (Category.assoc _ _ _).symm)
    · have hk : 1 ≤ k := by
        rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact l.A_pos
        · exact le_trans (by norm_num) l.three_le
      obtain ⟨q₀', hq₀, -⟩ := TorusExt.existsUnique_qkExt a.bimult σ (F' := F') rfl q₀
      obtain ⟨q', hq, -⟩ := TorusExt.existsUnique_qkExt P.D.tau_bimult σ (F' := F') rfl q
      let x' : TFK (R := R) F' ⟶ P.A.A := Over.homMk (spMap σ ≫ x.left) (by
        have w₂ : x.left ≫ P.A.A.hom = jFK (R := R) F := Over.w x
        show (spMap σ ≫ x.left) ≫ P.A.A.hom = jFK (R := R) F'
        rw [Category.assoc, w₂, jR])
      let σ' : F →ₐ[FractionRing R] F' := ⟨σ, fun _ => rfl⟩
      refine (TorsionExt.qkToAkU_iff_of_qkExt ⟨hL, h2, h3, h4, h5⟩ R I hR P.D P.A t.G t.semi P.U F F' σ' k hk q q' x x' hq
        rfl).2 ?_
      obtain ⟨τ, hτ, -⟩ := exists_qk_pull_equiv hL h2 R V g P.D.toPre W.P.D.toPre hD P.D.tau_bimult W.P.D.tau_bimult F' hF k
      obtain ⟨k₁, k₂⟩ := (hτ q' _).1 rfl
      refine toA_down hL hR hV m P W hD bc mbc hPU hm F' hF (σ uF) ha' hu' (spMap σ ≫ yF)
        (by rw [Category.assoc, hyF, jR, Category.assoc]) k p₀ s hs q₀' q' (τ q') x' (ArcSpecialise.qkExt_trans e₁ hq₀)
        k₁ k₂ ?_ (fun z => ?_) ?_
      · rw [k₁, AddEquiv.symm_apply_eq, hq.1, hq₀.1]; exact e₂
      · obtain ⟨n₁, n₂⟩ := pmaps_of_isPullGtF k₂ (χ' := W.e z) rfl
        refine (tr _ _ _).1 ((genRel_transfer T P.D.toPre.P.isLB W.P.D.toPre.P.isLB n₁ n₂ _ _).1 ?_)
        rw [← map_zpow₀, hq₀.1]
        exact (genRel_congr P.D.toPre.P.isLB a.D₀.P.isLB w (gtφ_ext rfl hq _) (gtφ_ext rfl hq₀ _) (q'.g.isGen _)
          (DVR.pullGen_isGen _ _ _ _ (q.g.isGen _) _) (q₀'.g.isGen _) (DVR.pullGen_isGen _ _ _ _ (q₀.g.isGen _) _)
          (fun p J hJ => val_corr hJ (hq.2.2 _) _) (fun p J hJ => val_corr hJ (hq₀.2.2 _) _) _).2
          ((genRel_pull_iff σ w _ _ _).2 (e₃ z))
      · show (spMap σ ≫ x.left) ≫ _ = _
        rw [Category.assoc, e₄, Category.assoc]
end GlobalTheory.ArcDataDescent
end
end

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
set_option maxHeartbeats 1000000
theorem solution : Laws → Laws2 → Laws3 → Laws4 → Laws5 → Laws6 → HomExtSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R] (I : Ideal R) (f : O' →+* R) (u : R), AdmBase R I → I ≠ ⊤ → Function.Injective f → ∀ (χ : Sp R ⟶ Y.X) (y : Sp (FractionRing R) ⟶ Xo.XF c), y ≫ Y.j = jK R ≫ χ → ∀ (t : SAB H (Sp R)) (m : SABMap t Y.t χ) (P : PELUnif I t), P.TorsionIso → ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDvr V → ∀ g : R →+* V, Function.Injective g → I.map g ≤ IsLocalRing.maximalIdeal V → ¬ IsUnit (g u) → (∀ x, x ≠ 0 → IsUnit (g (f x))) → Y.HasArcData a (IsLocalRing.maximalIdeal V) (g.comp f) (g u) (spMap g ≫ χ) → Y.HasArcData a I f u χ := by
  first | exact @GlobalTheory.ArcDataDescent.hasArcData_descends | exact GlobalTheory.ArcDataDescent.hasArcData_descends | (intros; apply GlobalTheory.ArcDataDescent.hasArcData_descends <;> assumption)
