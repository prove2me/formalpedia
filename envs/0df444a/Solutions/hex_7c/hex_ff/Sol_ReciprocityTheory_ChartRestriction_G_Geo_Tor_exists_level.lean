-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:26.53144+00:00
-- url     : https://prove2.me/submissions/c434830b-1be5-4317-b2fc-d7d39fd69fd9

import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_72.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsG
import Theorems.hex_30.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qkExtExists_g
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_b4.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_symm
import Theorems.hex_ca.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_b
import Theorems.hex_74.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_u
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_36.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gx_equiv
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_b1.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ix_add
import Theorems.hex_44.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_add
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {k : Type} [Field k] {bF : c.F →+* k} (a : ArcIn D l (RingHom.id c.F) k bF) {F : Type} [Field F] [IsAlgClosed F]
  [Algebra (FractionRing k) F]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) {y : (TF (R := k) F).left} {J} (hJ : Good a.D₀.P.L y J) (q : QkPt a.D₀ F l.M)
    (m : 𝓞 E) (hm : m ∈ l.Mb) : letI := H.starRing
    ∃ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∃ (q₀ : QkPt a.D₀ F l.M) (z : a.D₀.X),
      QkExt (algebraMap _ F) (a.eta v) q₀ ∧ q₀.y + l.M • z = star m • q.y ∧
      q₀.g.b * cP a.D₀ _ z = q.g.b ≫ a.oa.onB.act (star m) ∧ (q.g.b = 1 → ∀ χ, gx (𝟙 _) hJ q₀.g χ * ix (𝟙 _) hJ z χ =
        ⟨1, val (q.g.s (m • χ)) (𝟙 _) y J⟩) := by
  letI := H.starRing
  have hM0 : 0 < l.M := by have := l.three_le; omega
  let r : c.F := ⟨H.rt0, c.le (IntermediateField.subset_adjoin _ _ (by simp))⟩
  let z : c.F := ⟨zeta l.A, c.le (IntermediateField.subset_adjoin _ _ (by simp))⟩
  obtain ⟨-, I, -, -, hI⟩ := a.geom F r z rfl rfl ((algebraMap (FractionRing k) F).comp (algebraMap k _)) rfl
  obtain ⟨x, hx⟩ := I.onto _ hM0 q
  have hv : star m • x ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La) :=
    Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hm) Submodule.mem_top
  obtain ⟨q₀, h₀⟩ := qkExtExists_g k a.D₀ _ F (algebraMap _ F) (fun _ => rfl) _ (a.eta (star m • x))
  obtain ⟨q', y', ⟨b', s'⟩, e'⟩ := I.lin _ hM0 (star m) x
  obtain ⟨z₁, y₁, g₁⟩ := gx_equiv (𝟙 _) hJ hx
  obtain ⟨z₂, y₂, g₂⟩ := gx_equiv (𝟙 _) hJ e'
  obtain ⟨z₃, y₃, g₃⟩ := gx_equiv (𝟙 _) hJ (hI _ hv q₀ h₀)
  have := a.oa.onB.hom m
  have := a.oa.onB.hom (star m)
  have hr := a.oa.onB.rosati (star (star m))
  have hbal := a.oa.tau_bal (star (star m))
  rw [star_star (star m)] at hr hbal
  have := a.oa.onB.hom (star (star m))
  obtain ⟨u, hu, u₀⟩ := exists_ros hG a.D₀.P.isAb a.D₀.P.isLB _ _ hr
  have C := isCub_cubV a.D₀.cub (T := TF (R := k) F) hJ
  have cf : ∀ (x : 𝓞 E) χ, cP a.D₀ (TF (R := k) F) (x • χ) = cP a.D₀ _ χ ≫ a.oa.onB.act x := fun x χ => by
    rw [cP, a.oa.c_lin, ← Category.assoc]; rfl
  have ra := ros_add a.D₀.cub hG a.D₀.P.isAb _ _ u hu u₀ (T := TF (R := k) F) hJ
  let Ac : ∀ χ, Ex C (cP a.D₀ _ (star (star m) • χ)) →* Ex C (cP a.D₀ _ χ) := fun χ => MonoidHom.mk'
    (fun p => ⟨p.b ≫ a.oa.onB.act (star m), p.u * val₂ u y J (cP a.D₀ _ χ) p.b⟩) fun p p' =>
      Ex.ext (MonObj.mul_comp _ _ _) (by
        have e := congrArg Additive.ofMul (ra p.b p'.b (cP a.D₀ _ χ)).2
        apply Additive.ofMul.injective
        simp only [Ex.mul_u, Ex.mul_b, cf, ofMul_mul, ofMul_inv] at e ⊢
        linear_combination (norm := abel) e)
  have A₁ : ∀ χ, Ac χ (gx (𝟙 _) hJ (I.ev l.M x).g _) = gx (𝟙 _) hJ q'.g χ := fun χ =>
    Ex.ext (by show (𝟙 _ ≫ _) ≫ _ = 𝟙 _ ≫ _; rw [b', Category.assoc]) (by
      have e := (val_mul hJ _ _ _).symm.trans (val_corr hJ (s' u hu u₀ χ) (𝟙 _))
      rw [val_pull hJ, Category.id_comp] at e
      show _ * val₂ u y J _ (𝟙 _ ≫ _) = _
      rw [Category.id_comp]; exact e)
  have A₂ : ∀ χ w, Ac χ (ix (𝟙 _) hJ w _) = ix (𝟙 _) hJ (star m • w) χ := fun χ w => Ex.ext (cf _ _).symm (by
    let κ : TF (R := k) F ⟶ TK k := Over.homMk (𝟙 _ ≫ jFK (R := k) F) (by rw [Category.id_comp]; rfl)
    have e := (val_mul hJ _ _ _).symm.trans (val_corr hJ (hbal u hu u₀ χ w) κ.left)
    have e' : val (LB.pullGen a.D₀.P.L _ _ u (a.D₀.pt2 χ w)) κ.left y J = val₂ u y J (cP a.D₀ _ χ) (cP a.D₀ _ w) := by
      rw [val_pull hJ, val₂, ← comp_cP a.D₀ κ, ← comp_cP a.D₀ κ w, ← comp_lift]; rfl
    exact (congrArg₂ (· * ·) (tau_symm (𝟙 (TF (R := k) F)) hJ _ _) e'.symm).trans
      (e.trans (tau_symm (𝟙 (TF (R := k) F)) hJ _ _)))
  have key : ∀ χ, gx (𝟙 _) hJ q₀.g χ * ix (𝟙 _) hJ (z₃ - z₂ + star m • z₁) χ = Ac χ (gx (𝟙 _) hJ q.g _) := fun χ => by
    have i := ix_add (𝟙 _) hJ a.bimult (z₃ - z₂) z₂ χ
    rw [sub_add_cancel] at i
    have := (g₃ χ).symm.trans (g₂ χ)
    rw [i, ← _root_.mul_assoc, mul_left_inj] at this
    rw [g₁, map_mul, A₁, A₂, ix_add _ _ a.bimult, ← _root_.mul_assoc, this]
  refine ⟨_, hv, q₀, z₃ - z₂ + star m • z₁, h₀, ?_, ?_, fun hb χ => (key χ).trans (Ex.ext ?_ ?_)⟩
  · rw [y₁, smul_add (star m), ← y', smul_add, smul_sub, smul_comm (star m) l.M]
    linear_combination (norm := abel) y₂ - y₃
  · have := congrArg Ex.b (key 0)
    exact (congrArg (· * _) (Category.id_comp _).symm).trans (this.trans (congrArg (· ≫ _) (Category.id_comp _)))
  · show (𝟙 _ ≫ q.g.b) ≫ _ = 1
    rw [Category.id_comp, hb, MonObj.one_comp]
  · have e := (ra 1 1 (cP a.D₀ _ χ)).2
    rw [_root_.mul_one, MonObj.one_comp (a.oa.onB.act (star m)), C.face₃, C.face₃, _root_.mul_one, _root_.one_mul] at e
    show val (q.g.s (star (star m) • χ)) _ y J * val₂ u y J _ (𝟙 _ ≫ q.g.b) = _
    have e₁ : val₂ u y J (cP a.D₀ _ χ) (𝟙 _ ≫ q.g.b) = 1 := by rw [Category.id_comp, hb, mul_eq_left.1 e.symm]
    rw [e₁, _root_.mul_one, star_star]; rfl
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
